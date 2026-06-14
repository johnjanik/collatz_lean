/*
 * collatz_tree_branch_locus.c — Branch Locus Overlay on Collatz Tree
 * ==================================================================
 * Produces 4 high-resolution PNGs showing the k=216 branch locus
 * overlaid on / through the Collatz tree:
 *
 *   1. tree_cell_type.png   — nodes colored by cell type (branch/pure-even/pure-odd)
 *   2. tree_p_odd_heatmap.png — nodes colored by cell p_odd (blue→white→red)
 *   3. tree_rg_collapsed.png  — RG collapsed: cell-supernodes at centroids
 *   4. tree_combined.png      — side-by-side: cell-type (left) + RG (right)
 *
 * Compile:
 *   gcc -O3 -march=native -o collatz_tree_branch_locus collatz_tree_branch_locus.c \
 *       $(pkg-config --cflags --libs cairo) -lm
 *
 * Run:
 *   ./collatz_tree_branch_locus [N] [MAX_START] [SEED]
 *   defaults: N=50000  MAX_START=10000000  SEED=42
 */

#include <cairo/cairo.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ─── Parameters ──────────────────────────────────────────────────── */
#define ANGLE_EVEN_DEG   8.65
#define ANGLE_ODD_DEG   16.0
#define EDGE_SCALE_K    12.0
#define THICKNESS_MIN    0.3
#define THICKNESS_MAX    4.5
#define ROTATION_DEG   -50.0

#define IMG_W  4800
#define IMG_H  2700

#define BG_R 0.980
#define BG_G 0.973
#define BG_B 0.961

/* k=216 branch locus */
#define K_VAL 216
#define GRID_SIZE (K_VAL * K_VAL)  /* 46656 cells */

/* Cell types */
#define CELL_EMPTY     0
#define CELL_PURE_EVEN 1
#define CELL_PURE_ODD  2
#define CELL_BRANCH    3

/* ─── Dynamic array ───────────────────────────────────────────────── */
typedef struct { int64_t *d; int len, cap; } i64vec;

static void vec_init(i64vec *v, int cap)
{
    v->d   = malloc(cap * sizeof(int64_t));
    v->len = 0;
    v->cap = cap;
}
static void vec_push(i64vec *v, int64_t x)
{
    if (v->len == v->cap) {
        v->cap *= 2;
        v->d = realloc(v->d, v->cap * sizeof(int64_t));
    }
    v->d[v->len++] = x;
}
static void vec_free(i64vec *v) { free(v->d); v->d = NULL; }

/* ─── Edge hash table ─────────────────────────────────────────────── */
#define EDGE_HT_CAP (1 << 22)  /* ~4M buckets for 50k trajectories */
#define EDGE_HT_MASK (EDGE_HT_CAP - 1)

typedef struct {
    int64_t parent, child;
    int     freq;
} EdgeEntry;

static EdgeEntry *edge_ht;
static int        edge_ht_used = 0;

static uint64_t edge_hash(int64_t a, int64_t b)
{
    uint64_t h = (uint64_t)a * 2654435761ULL ^ (uint64_t)b * 40503ULL;
    return h;
}

static int edge_add(int64_t parent, int64_t child)
{
    uint64_t h = edge_hash(parent, child) & EDGE_HT_MASK;
    for (;;) {
        if (edge_ht[h].freq == 0) {
            edge_ht[h].parent = parent;
            edge_ht[h].child  = child;
            edge_ht[h].freq   = 1;
            edge_ht_used++;
            return 1;
        }
        if (edge_ht[h].parent == parent && edge_ht[h].child == child) {
            edge_ht[h].freq++;
            return 0;
        }
        h = (h + 1) & EDGE_HT_MASK;
    }
}

/* ─── Node position hash table ────────────────────────────────────── */
#define NODE_HT_CAP (1 << 22)
#define NODE_HT_MASK (NODE_HT_CAP - 1)

typedef struct {
    int64_t id;
    double  x, y, angle;
    int     filled;
} NodeEntry;

static NodeEntry *node_ht;

static NodeEntry *node_find(int64_t id)
{
    uint64_t h = (uint64_t)id * 2654435761ULL & NODE_HT_MASK;
    for (;;) {
        if (!node_ht[h].filled) return NULL;
        if (node_ht[h].id == id) return &node_ht[h];
        h = (h + 1) & NODE_HT_MASK;
    }
}

static NodeEntry *node_insert(int64_t id, double x, double y, double angle)
{
    uint64_t h = (uint64_t)id * 2654435761ULL & NODE_HT_MASK;
    for (;;) {
        if (!node_ht[h].filled) {
            node_ht[h].id     = id;
            node_ht[h].x      = x;
            node_ht[h].y      = y;
            node_ht[h].angle  = angle;
            node_ht[h].filled = 1;
            return &node_ht[h];
        }
        if (node_ht[h].id == id) return &node_ht[h];
        h = (h + 1) & NODE_HT_MASK;
    }
}

/* ─── Cell assignment hash table (node_id → cell index) ───────────── */
#define CELL_HT_CAP (1 << 22)
#define CELL_HT_MASK (CELL_HT_CAP - 1)

typedef struct {
    int64_t id;
    int     cell_idx;  /* r2*216 + r3 */
    int     filled;
} CellAssign;

static CellAssign *cell_ht;

static int cell_ht_find(int64_t id)
{
    uint64_t h = (uint64_t)id * 2654435761ULL & CELL_HT_MASK;
    for (;;) {
        if (!cell_ht[h].filled) return -1;
        if (cell_ht[h].id == id) return cell_ht[h].cell_idx;
        h = (h + 1) & CELL_HT_MASK;
    }
}

static void cell_ht_insert(int64_t id, int cell_idx)
{
    uint64_t h = (uint64_t)id * 2654435761ULL & CELL_HT_MASK;
    for (;;) {
        if (!cell_ht[h].filled) {
            cell_ht[h].id       = id;
            cell_ht[h].cell_idx = cell_idx;
            cell_ht[h].filled   = 1;
            return;
        }
        if (cell_ht[h].id == id) return;  /* first encounter wins */
        h = (h + 1) & CELL_HT_MASK;
    }
}

/* ─── Children adjacency (for BFS) ───────────────────────────────── */
#define MAX_CHILDREN 4000000
typedef struct { int64_t parent; int64_t child; } ChildPair;
static ChildPair *children_arr;
static int        n_children = 0;

static int cmp_child_pair(const void *a, const void *b)
{
    int64_t da = ((const ChildPair *)a)->parent;
    int64_t db = ((const ChildPair *)b)->parent;
    return (da > db) - (da < db);
}

/* ─── BFS queue ───────────────────────────────────────────────────── */
#define QUEUE_CAP (1 << 22)
static int64_t *bfs_queue;

/* ─── Transition hash table (cell→cell edges for RG graph) ────────── */
#define TRANS_HT_CAP (1 << 18)  /* 256K buckets */
#define TRANS_HT_MASK (TRANS_HT_CAP - 1)

typedef struct {
    int cell_from, cell_to;
    int count;
} TransEntry;

static TransEntry *trans_ht;
static int trans_ht_used = 0;

/* Collected transitions for drawing */
typedef struct {
    int from, to;
    int count;
} TransRecord;

static uint64_t trans_hash(int a, int b)
{
    return (uint64_t)a * 2654435761ULL ^ (uint64_t)b * 40503ULL;
}

static void trans_add(int cell_from, int cell_to)
{
    if (cell_from < 0 || cell_to < 0) return;
    uint64_t h = trans_hash(cell_from, cell_to) & TRANS_HT_MASK;
    for (;;) {
        if (trans_ht[h].count == 0) {
            trans_ht[h].cell_from = cell_from;
            trans_ht[h].cell_to   = cell_to;
            trans_ht[h].count     = 1;
            trans_ht_used++;
            return;
        }
        if (trans_ht[h].cell_from == cell_from &&
            trans_ht[h].cell_to   == cell_to) {
            trans_ht[h].count++;
            return;
        }
        h = (h + 1) & TRANS_HT_MASK;
    }
}

/* ─── Branch locus grids ──────────────────────────────────────────── */
static int64_t even_grid[GRID_SIZE];
static int64_t odd_grid[GRID_SIZE];

/* Cell classification */
static int    cell_type[GRID_SIZE];
static double cell_p_odd[GRID_SIZE];

/* RG collapsed data */
static double cell_cx[GRID_SIZE], cell_cy[GRID_SIZE];
static int    cell_members[GRID_SIZE];

/* ─── Colormap: frequency (dark purple → gold) ────────────────────── */
typedef struct { double r, g, b; } RGB;

static const RGB freq_cmap[] = {
    {0.102, 0.039, 0.180},
    {0.239, 0.110, 0.431},
    {0.420, 0.184, 0.627},
    {0.608, 0.137, 0.208},
    {0.769, 0.118, 0.227},
    {0.910, 0.271, 0.110},
    {0.957, 0.518, 0.176},
    {0.961, 0.651, 0.137},
    {0.988, 0.788, 0.388},
    {0.992, 0.910, 0.690},
};
#define FREQ_CMAP_N 10

static RGB freq_cmap_sample(double t)
{
    if (t <= 0.0) return freq_cmap[0];
    if (t >= 1.0) return freq_cmap[FREQ_CMAP_N - 1];
    double f = t * (FREQ_CMAP_N - 1);
    int    i = (int)f;
    double u = f - i;
    if (i >= FREQ_CMAP_N - 1) return freq_cmap[FREQ_CMAP_N - 1];
    return (RGB){
        freq_cmap[i].r + u * (freq_cmap[i+1].r - freq_cmap[i].r),
        freq_cmap[i].g + u * (freq_cmap[i+1].g - freq_cmap[i].g),
        freq_cmap[i].b + u * (freq_cmap[i+1].b - freq_cmap[i].b),
    };
}

/* p_odd heatmap: blue(0) → white(0.25) → red(0.5) */
static RGB podd_cmap_sample(double p)
{
    if (p <= 0.0)  return (RGB){0.1, 0.2, 0.8};   /* blue */
    if (p >= 0.5)  return (RGB){0.85, 0.1, 0.1};   /* red */
    if (p <= 0.25) {
        double t = p / 0.25;
        return (RGB){
            0.1  + t * (0.95 - 0.1),
            0.2  + t * (0.95 - 0.2),
            0.8  + t * (0.95 - 0.8),
        };
    }
    /* 0.25 → 0.5 */
    double t = (p - 0.25) / 0.25;
    return (RGB){
        0.95 + t * (0.85 - 0.95),
        0.95 + t * (0.1  - 0.95),
        0.95 + t * (0.1  - 0.95),
    };
}

/* Cell type colors */
static RGB cell_type_color(int ct)
{
    switch (ct) {
    case CELL_BRANCH:    return (RGB){0.15, 0.75, 0.25};  /* green */
    case CELL_PURE_EVEN: return (RGB){0.1,  0.75, 0.80};  /* cyan */
    case CELL_PURE_ODD:  return (RGB){0.85, 0.15, 0.55};  /* magenta */
    default:             return (RGB){0.5,  0.5,  0.5};    /* grey (empty) */
    }
}

/* ─── Collected edges for sorted rendering ────────────────────────── */
typedef struct {
    double x0, y0, x1, y1;
    double freq_log;
} DrawEdge;

static int cmp_draw_edge(const void *a, const void *b)
{
    double fa = ((const DrawEdge *)a)->freq_log;
    double fb = ((const DrawEdge *)b)->freq_log;
    return (fa > fb) - (fa < fb);
}

/* ─── Fisher-Yates partial shuffle ────────────────────────────────── */
static void sample_unique(int64_t *out, int n, int64_t max_val, unsigned seed)
{
    /* For large max_val, use LCG-based sampling instead of full array */
    srand(seed);
    /* Simple approach: generate random values, accept unique */
    /* For N << MAX_START, collision probability is low */
    for (int i = 0; i < n; i++) {
        out[i] = 1 + ((int64_t)rand() * 32768LL + rand()) % max_val;
    }
}

/* ─── Helper: draw tree edges at given alpha ──────────────────────── */
static void draw_tree_edges(cairo_t *cr, DrawEdge *draw, int n_draw,
                            double max_freq_log, double alpha_mult,
                            double off_x, double off_y, double scale,
                            double xmin, double ymax)
{
    #define MAP_X(wx) (off_x + ((wx) - xmin) * scale)
    #define MAP_Y(wy) (off_y + (ymax - (wy)) * scale)

    for (int i = 0; i < n_draw; i++) {
        double t = (max_freq_log > 0)
                 ? draw[i].freq_log / max_freq_log : 0;
        double lw = THICKNESS_MIN + (THICKNESS_MAX - THICKNESS_MIN) * t;
        RGB col = freq_cmap_sample(t);

        cairo_set_line_width(cr, lw);
        cairo_set_source_rgba(cr, col.r, col.g, col.b, 0.40 * alpha_mult);
        cairo_move_to(cr, MAP_X(draw[i].x0), MAP_Y(draw[i].y0));
        cairo_line_to(cr, MAP_X(draw[i].x1), MAP_Y(draw[i].y1));
        cairo_stroke(cr);
    }
    #undef MAP_X
    #undef MAP_Y
}

/* ─── Helper: draw cell-type dots on tree ─────────────────────────── */
static void draw_cell_type_dots(cairo_t *cr,
                                double off_x, double off_y, double scale,
                                double xmin, double ymax,
                                double dot_radius)
{
    #define MAP_X(wx) (off_x + ((wx) - xmin) * scale)
    #define MAP_Y(wy) (off_y + (ymax - (wy)) * scale)

    for (int i = 0; i < NODE_HT_CAP; i++) {
        if (!node_ht[i].filled) continue;
        int cidx = cell_ht_find(node_ht[i].id);
        if (cidx < 0) continue;
        int ct = cell_type[cidx];
        if (ct == CELL_EMPTY) continue;
        RGB col = cell_type_color(ct);
        cairo_set_source_rgba(cr, col.r, col.g, col.b, 0.85);
        cairo_arc(cr, MAP_X(node_ht[i].x), MAP_Y(node_ht[i].y),
                  dot_radius, 0, 2 * M_PI);
        cairo_fill(cr);
    }
    #undef MAP_X
    #undef MAP_Y
}

/* ─── Helper: draw p_odd dots on tree ─────────────────────────────── */
static void draw_podd_dots(cairo_t *cr,
                           double off_x, double off_y, double scale,
                           double xmin, double ymax,
                           double dot_radius)
{
    #define MAP_X(wx) (off_x + ((wx) - xmin) * scale)
    #define MAP_Y(wy) (off_y + (ymax - (wy)) * scale)

    for (int i = 0; i < NODE_HT_CAP; i++) {
        if (!node_ht[i].filled) continue;
        int cidx = cell_ht_find(node_ht[i].id);
        if (cidx < 0) continue;
        if (cell_type[cidx] == CELL_EMPTY) continue;
        double p = cell_p_odd[cidx];
        RGB col = podd_cmap_sample(p);
        cairo_set_source_rgba(cr, col.r, col.g, col.b, 0.85);
        cairo_arc(cr, MAP_X(node_ht[i].x), MAP_Y(node_ht[i].y),
                  dot_radius, 0, 2 * M_PI);
        cairo_fill(cr);
    }
    #undef MAP_X
    #undef MAP_Y
}

/* ================================================================== */
int main(int argc, char **argv)
{
    int N             = 50000;
    int64_t MAX_START = 10000000;
    int SEED          = 42;

    if (argc > 1) N         = atoi(argv[1]);
    if (argc > 2) MAX_START = atoll(argv[2]);
    if (argc > 3) SEED      = atoi(argv[3]);

    char subtitle[512];  /* reused across render passes */

    printf("Collatz Tree + Branch Locus: N=%d  MAX_START=%lld  SEED=%d\n",
           N, (long long)MAX_START, SEED);
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    /* ── Allocate hash tables on heap ─────────────────────────────── */
    edge_ht      = calloc(EDGE_HT_CAP, sizeof(EdgeEntry));
    node_ht      = calloc(NODE_HT_CAP, sizeof(NodeEntry));
    cell_ht      = calloc(CELL_HT_CAP, sizeof(CellAssign));
    children_arr = malloc(MAX_CHILDREN * sizeof(ChildPair));
    bfs_queue    = malloc(QUEUE_CAP * sizeof(int64_t));
    trans_ht     = calloc(TRANS_HT_CAP, sizeof(TransEntry));

    if (!edge_ht || !node_ht || !cell_ht || !children_arr || !bfs_queue || !trans_ht) {
        fprintf(stderr, "Memory allocation failed\n");
        return 1;
    }

    memset(even_grid, 0, sizeof(even_grid));
    memset(odd_grid, 0, sizeof(odd_grid));

    /* ── 1. Select starting points ────────────────────────────────── */
    int64_t *starts = malloc(N * sizeof(int64_t));
    sample_unique(starts, N, MAX_START, SEED);

    /* ── 2. Trace trajectories, build edges + branch locus ────────── */
    printf("  Computing sequences + branch locus...\n");

    int64_t longest_start = 0;
    int     longest_len   = 0;
    i64vec  seq;
    vec_init(&seq, 2048);

    for (int si = 0; si < N; si++) {
        int64_t n = starts[si];
        seq.len = 0;
        vec_push(&seq, n);

        /* Forward trajectory: trace n → 1, tracking (ν₂, ν₃) */
        int64_t cur = n;
        int nu2 = 0, nu3 = 0;  /* running step counts */

        while (cur != 1) {
            if (cur & 1) {
                /* Odd step: 3n+1 */
                int r2 = nu2 % K_VAL;
                int r3 = nu3 % K_VAL;
                int cidx = r2 * K_VAL + r3;
                odd_grid[cidx]++;
                cell_ht_insert(cur, cidx);
                cur = 3 * cur + 1;
                nu3++;
            } else {
                /* Even step: n/2 */
                int r2 = nu2 % K_VAL;
                int r3 = nu3 % K_VAL;
                int cidx = r2 * K_VAL + r3;
                even_grid[cidx]++;
                cell_ht_insert(cur, cidx);
                cur = cur >> 1;
                nu2++;
            }
            vec_push(&seq, cur);
        }
        /* Also assign cell to the terminal 1 */
        {
            int r2 = nu2 % K_VAL;
            int r3 = nu3 % K_VAL;
            cell_ht_insert(1, r2 * K_VAL + r3);
        }

        int path_len = seq.len - 1;
        if (path_len > longest_len) {
            longest_len   = path_len;
            longest_start = n;
        }

        /* Reversed edges: walk 1 → ... → n (tree direction) */
        for (int i = seq.len - 1; i > 0; i--) {
            int64_t parent = seq.d[i];
            int64_t child  = seq.d[i - 1];
            int is_new = edge_add(parent, child);
            if (is_new && n_children < MAX_CHILDREN) {
                children_arr[n_children].parent = parent;
                children_arr[n_children].child  = child;
                n_children++;
            }
        }

        if ((si + 1) % 10000 == 0)
            printf("    %d/%d trajectories traced\n", si + 1, N);
    }
    vec_free(&seq);
    printf("  Longest path: %lld (%d steps)\n",
           (long long)longest_start, longest_len);
    printf("  Unique edges: %d, children: %d\n", edge_ht_used, n_children);

    /* ── 3. Classify cells ────────────────────────────────────────── */
    printf("  Classifying k=%d cells...\n", K_VAL);
    int n_branch = 0, n_pure_even = 0, n_pure_odd = 0, n_empty = 0;

    for (int i = 0; i < GRID_SIZE; i++) {
        int64_t e = even_grid[i], o = odd_grid[i];
        if (e + o == 0) {
            cell_type[i] = CELL_EMPTY;
            cell_p_odd[i] = 0.0;
            n_empty++;
        } else if (o == 0) {
            cell_type[i] = CELL_PURE_EVEN;
            cell_p_odd[i] = 0.0;
            n_pure_even++;
        } else if (e == 0) {
            cell_type[i] = CELL_PURE_ODD;
            cell_p_odd[i] = 1.0;
            n_pure_odd++;
        } else {
            cell_type[i] = CELL_BRANCH;
            cell_p_odd[i] = (double)o / (double)(e + o);
            n_branch++;
        }
    }
    printf("    branch=%d  pure_even=%d  pure_odd=%d  empty=%d\n",
           n_branch, n_pure_even, n_pure_odd, n_empty);

    /* ── 4. BFS from root to assign positions ─────────────────────── */
    printf("  Positioning nodes via BFS...\n");

    double angle_even = ANGLE_EVEN_DEG * M_PI / 180.0;
    double angle_odd  = ANGLE_ODD_DEG  * M_PI / 180.0;

    qsort(children_arr, n_children, sizeof(ChildPair), cmp_child_pair);

    node_insert(1, 0.0, 0.0, M_PI / 2.0);

    int qhead = 0, qtail = 0;
    bfs_queue[qtail++] = 1;

    while (qhead < qtail) {
        int64_t nd = bfs_queue[qhead++];
        NodeEntry *pn = node_find(nd);
        if (!pn) continue;

        double px = pn->x, py = pn->y, heading = pn->angle;

        /* Binary search for first child */
        int lo = 0, hi = n_children;
        while (lo < hi) {
            int mid = (lo + hi) / 2;
            if (children_arr[mid].parent < nd) lo = mid + 1;
            else hi = mid;
        }
        for (int ci = lo; ci < n_children && children_arr[ci].parent == nd; ci++) {
            int64_t ch = children_arr[ci].child;
            if (node_find(ch)) continue;

            double new_heading;
            if (ch % 2 == 0)
                new_heading = heading + angle_even;
            else
                new_heading = heading - angle_odd;

            double edge_len = EDGE_SCALE_K / log10((double)ch + 1.0);
            double cx = px + edge_len * cos(new_heading);
            double cy = py + edge_len * sin(new_heading);

            node_insert(ch, cx, cy, new_heading);
            if (qtail < QUEUE_CAP)
                bfs_queue[qtail++] = ch;
        }
    }
    int n_nodes = qtail;
    printf("  Positioned %d nodes\n", n_nodes);

    /* ── 5. Rotate all coordinates ────────────────────────────────── */
    double rot = ROTATION_DEG * M_PI / 180.0;
    double cosrot = cos(rot), sinrot = sin(rot);

    for (int i = 0; i < NODE_HT_CAP; i++) {
        if (!node_ht[i].filled) continue;
        double x = node_ht[i].x, y = node_ht[i].y;
        node_ht[i].x = x * cosrot - y * sinrot;
        node_ht[i].y = x * sinrot + y * cosrot;
    }

    /* ── 6. Build RG collapsed data ───────────────────────────────── */
    printf("  Building RG collapsed graph...\n");
    memset(cell_cx, 0, sizeof(cell_cx));
    memset(cell_cy, 0, sizeof(cell_cy));
    memset(cell_members, 0, sizeof(cell_members));

    /* Accumulate centroid positions per cell */
    for (int i = 0; i < NODE_HT_CAP; i++) {
        if (!node_ht[i].filled) continue;
        int cidx = cell_ht_find(node_ht[i].id);
        if (cidx < 0) continue;
        cell_cx[cidx] += node_ht[i].x;
        cell_cy[cidx] += node_ht[i].y;
        cell_members[cidx]++;
    }
    /* Finalize centroids */
    int n_supernodes = 0;
    for (int i = 0; i < GRID_SIZE; i++) {
        if (cell_members[i] > 0) {
            cell_cx[i] /= cell_members[i];
            cell_cy[i] /= cell_members[i];
            n_supernodes++;
        }
    }
    printf("    %d supernodes (cells with positioned members)\n", n_supernodes);

    /* Build cell-to-cell transitions from edge data */
    for (int i = 0; i < EDGE_HT_CAP; i++) {
        if (edge_ht[i].freq == 0) continue;
        int cf = cell_ht_find(edge_ht[i].parent);
        int ct = cell_ht_find(edge_ht[i].child);
        if (cf >= 0 && ct >= 0 && cf != ct) {
            /* Add with multiplicity */
            for (int j = 0; j < edge_ht[i].freq; j++)
                trans_add(cf, ct);
        }
    }
    printf("    %d unique cell-to-cell transitions\n", trans_ht_used);

    /* Collect transitions into array */
    TransRecord *trans_arr = malloc(trans_ht_used * sizeof(TransRecord));
    int n_trans = 0;
    int max_trans_count = 0;
    for (int i = 0; i < TRANS_HT_CAP; i++) {
        if (trans_ht[i].count == 0) continue;
        trans_arr[n_trans].from  = trans_ht[i].cell_from;
        trans_arr[n_trans].to    = trans_ht[i].cell_to;
        trans_arr[n_trans].count = trans_ht[i].count;
        if (trans_ht[i].count > max_trans_count)
            max_trans_count = trans_ht[i].count;
        n_trans++;
    }

    /* ── 7. Collect drawable edges ────────────────────────────────── */
    printf("  Collecting drawable edges...\n");
    DrawEdge *draw = malloc(edge_ht_used * sizeof(DrawEdge));
    int n_draw = 0;
    double max_freq_log = 0;

    for (int i = 0; i < EDGE_HT_CAP; i++) {
        if (edge_ht[i].freq == 0) continue;
        NodeEntry *np = node_find(edge_ht[i].parent);
        NodeEntry *nc = node_find(edge_ht[i].child);
        if (!np || !nc) continue;

        double fl = log10((double)edge_ht[i].freq + 1.0);
        if (fl > max_freq_log) max_freq_log = fl;

        draw[n_draw].x0 = np->x;
        draw[n_draw].y0 = np->y;
        draw[n_draw].x1 = nc->x;
        draw[n_draw].y1 = nc->y;
        draw[n_draw].freq_log = fl;
        n_draw++;
    }
    printf("  %d drawable edges, max_freq_log=%.3f\n", n_draw, max_freq_log);
    qsort(draw, n_draw, sizeof(DrawEdge), cmp_draw_edge);

    /* ── 8. Compute bounding box ──────────────────────────────────── */
    double xmin = 1e18, xmax = -1e18, ymin = 1e18, ymax = -1e18;
    for (int i = 0; i < NODE_HT_CAP; i++) {
        if (!node_ht[i].filled) continue;
        if (node_ht[i].x < xmin) xmin = node_ht[i].x;
        if (node_ht[i].x > xmax) xmax = node_ht[i].x;
        if (node_ht[i].y < ymin) ymin = node_ht[i].y;
        if (node_ht[i].y > ymax) ymax = node_ht[i].y;
    }
    double xrange = xmax - xmin, yrange = ymax - ymin;
    double pad = 0.04;
    xmin -= xrange * pad; xmax += xrange * pad;
    ymin -= yrange * pad; ymax += yrange * pad;
    xrange = xmax - xmin; yrange = ymax - ymin;

    double scale_x = (IMG_W - 40) / xrange;
    double scale_y = (IMG_H - 40) / yrange;
    double scale   = (scale_x < scale_y) ? scale_x : scale_y;

    double off_x = 20 + ((IMG_W - 40) - xrange * scale) / 2.0;
    double off_y = 20 + ((IMG_H - 40) - yrange * scale) / 2.0;

    /* ── RENDER 1: Cell Type Overlay ──────────────────────────────── */
    printf("  Rendering tree_cell_type.png...\n");
    {
        cairo_surface_t *sf = cairo_image_surface_create(
            CAIRO_FORMAT_ARGB32, IMG_W, IMG_H);
        cairo_t *cr = cairo_create(sf);

        cairo_set_source_rgb(cr, BG_R, BG_G, BG_B);
        cairo_paint(cr);
        cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
        cairo_set_antialias(cr, CAIRO_ANTIALIAS_BEST);

        /* Tree edges at 40% alpha */
        draw_tree_edges(cr, draw, n_draw, max_freq_log, 1.0,
                        off_x, off_y, scale, xmin, ymax);

        /* Cell-type colored dots */
        draw_cell_type_dots(cr, off_x, off_y, scale, xmin, ymax, 2.5);

        /* Legend */
        cairo_select_font_face(cr, "sans-serif",
            CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
        cairo_set_font_size(cr, 28);

        double lx = 50, ly = IMG_H - 200;
        const char *labels[] = {"Branch", "Pure-even", "Pure-odd"};
        int types[] = {CELL_BRANCH, CELL_PURE_EVEN, CELL_PURE_ODD};
        for (int i = 0; i < 3; i++) {
            RGB c = cell_type_color(types[i]);
            cairo_set_source_rgb(cr, c.r, c.g, c.b);
            cairo_arc(cr, lx, ly + i * 40, 10, 0, 2 * M_PI);
            cairo_fill(cr);
            cairo_move_to(cr, lx + 20, ly + i * 40 + 8);
            cairo_show_text(cr, labels[i]);
        }

        /* Title */
        cairo_set_font_size(cr, 42);
        cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
        cairo_move_to(cr, 50, 60);
        cairo_show_text(cr, "Collatz Tree \xe2\x80\x94 k=216 Branch Locus Cell Type");

        cairo_set_font_size(cr, 22);
        cairo_set_source_rgb(cr, 0.3, 0.2, 0.4);
        char subtitle[256];
        snprintf(subtitle, sizeof(subtitle),
                 "%d trajectories, max start %lld  |  %d branch / %d pure-even / %d pure-odd",
                 N, (long long)MAX_START, n_branch, n_pure_even, n_pure_odd);
        cairo_move_to(cr, 50, 95);
        cairo_show_text(cr, subtitle);

        cairo_surface_write_to_png(sf, "tree_cell_type.png");
        cairo_destroy(cr);
        cairo_surface_destroy(sf);
    }

    /* ── RENDER 2: p_odd Heatmap ──────────────────────────────────── */
    printf("  Rendering tree_p_odd_heatmap.png...\n");
    {
        cairo_surface_t *sf = cairo_image_surface_create(
            CAIRO_FORMAT_ARGB32, IMG_W, IMG_H);
        cairo_t *cr = cairo_create(sf);

        cairo_set_source_rgb(cr, BG_R, BG_G, BG_B);
        cairo_paint(cr);
        cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
        cairo_set_antialias(cr, CAIRO_ANTIALIAS_BEST);

        draw_tree_edges(cr, draw, n_draw, max_freq_log, 1.0,
                        off_x, off_y, scale, xmin, ymax);

        draw_podd_dots(cr, off_x, off_y, scale, xmin, ymax, 2.5);

        /* Colorbar legend */
        cairo_select_font_face(cr, "sans-serif",
            CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);

        double bx = 50, by = IMG_H - 200;
        double bw = 200, bh = 20;
        for (int i = 0; i < (int)bw; i++) {
            double p = 0.5 * (double)i / bw;
            RGB c = podd_cmap_sample(p);
            cairo_set_source_rgb(cr, c.r, c.g, c.b);
            cairo_rectangle(cr, bx + i, by, 1, bh);
            cairo_fill(cr);
        }
        /* Labels */
        cairo_set_font_size(cr, 18);
        cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
        cairo_move_to(cr, bx, by - 8);
        cairo_show_text(cr, "p(odd)");
        cairo_set_font_size(cr, 14);
        cairo_move_to(cr, bx - 5, by + bh + 18);
        cairo_show_text(cr, "0");
        cairo_move_to(cr, bx + bw/2 - 10, by + bh + 18);
        cairo_show_text(cr, "0.25");
        cairo_move_to(cr, bx + bw - 10, by + bh + 18);
        cairo_show_text(cr, "0.5");

        /* Title */
        cairo_set_font_size(cr, 42);
        cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
        cairo_move_to(cr, 50, 60);
        cairo_show_text(cr, "Collatz Tree \xe2\x80\x94 k=216 Branch Locus p(odd) Heatmap");

        cairo_set_font_size(cr, 22);
        cairo_set_source_rgb(cr, 0.3, 0.2, 0.4);
        snprintf(subtitle, sizeof(subtitle),
                 "%d trajectories, max start %lld",
                 N, (long long)MAX_START);
        cairo_move_to(cr, 50, 95);
        cairo_show_text(cr, subtitle);

        cairo_surface_write_to_png(sf, "tree_p_odd_heatmap.png");
        cairo_destroy(cr);
        cairo_surface_destroy(sf);
    }

    /* ── RENDER 3: RG Collapsed Graph ─────────────────────────────── */
    printf("  Rendering tree_rg_collapsed.png...\n");
    {
        cairo_surface_t *sf = cairo_image_surface_create(
            CAIRO_FORMAT_ARGB32, IMG_W, IMG_H);
        cairo_t *cr = cairo_create(sf);

        cairo_set_source_rgb(cr, BG_R, BG_G, BG_B);
        cairo_paint(cr);
        cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
        cairo_set_antialias(cr, CAIRO_ANTIALIAS_BEST);

        #define RG_MAP_X(wx) (off_x + ((wx) - xmin) * scale)
        #define RG_MAP_Y(wy) (off_y + (ymax - (wy)) * scale)

        /* Ghost of original tree edges at very low alpha */
        draw_tree_edges(cr, draw, n_draw, max_freq_log, 0.12,
                        off_x, off_y, scale, xmin, ymax);

        /* Transition edges between cell centroids */
        double max_trans_log = log10((double)max_trans_count + 1.0);
        for (int i = 0; i < n_trans; i++) {
            int cf = trans_arr[i].from;
            int ct = trans_arr[i].to;
            if (cell_members[cf] == 0 || cell_members[ct] == 0) continue;

            double t = log10((double)trans_arr[i].count + 1.0) / (max_trans_log > 0 ? max_trans_log : 1.0);
            double lw = 0.3 + 3.0 * t;

            cairo_set_line_width(cr, lw);
            cairo_set_source_rgba(cr, 0.3, 0.3, 0.5, 0.15 + 0.35 * t);
            cairo_move_to(cr, RG_MAP_X(cell_cx[cf]), RG_MAP_Y(cell_cy[cf]));
            cairo_line_to(cr, RG_MAP_X(cell_cx[ct]), RG_MAP_Y(cell_cy[ct]));
            cairo_stroke(cr);
        }

        /* Cell supernodes */
        for (int i = 0; i < GRID_SIZE; i++) {
            if (cell_members[i] == 0) continue;
            double r = 2.0 + 3.0 * log10((double)cell_members[i] + 1.0);
            RGB col = cell_type_color(cell_type[i]);
            /* Filled circle with border */
            cairo_set_source_rgba(cr, col.r, col.g, col.b, 0.80);
            cairo_arc(cr, RG_MAP_X(cell_cx[i]), RG_MAP_Y(cell_cy[i]),
                      r, 0, 2 * M_PI);
            cairo_fill(cr);
            cairo_set_source_rgba(cr, 0.0, 0.0, 0.0, 0.30);
            cairo_set_line_width(cr, 0.5);
            cairo_arc(cr, RG_MAP_X(cell_cx[i]), RG_MAP_Y(cell_cy[i]),
                      r, 0, 2 * M_PI);
            cairo_stroke(cr);
        }

        /* Title + annotation */
        cairo_select_font_face(cr, "sans-serif",
            CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
        cairo_set_font_size(cr, 42);
        cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
        cairo_move_to(cr, 50, 60);
        cairo_show_text(cr, "RG Collapsed Graph \xe2\x80\x94 k=216 Cell Supernodes");

        cairo_set_font_size(cr, 22);
        cairo_set_source_rgb(cr, 0.3, 0.2, 0.4);
        snprintf(subtitle, sizeof(subtitle),
                 "%d supernodes (%d branch / %d pure-even / %d pure-odd)  |  %d transitions",
                 n_supernodes, n_branch, n_pure_even, n_pure_odd, n_trans);
        cairo_move_to(cr, 50, 95);
        cairo_show_text(cr, subtitle);

        /* Legend */
        double lx = 50, ly = IMG_H - 200;
        cairo_set_font_size(cr, 24);
        const char *labels[] = {"Branch cell", "Pure-even cell", "Pure-odd cell"};
        int types[] = {CELL_BRANCH, CELL_PURE_EVEN, CELL_PURE_ODD};
        for (int i = 0; i < 3; i++) {
            RGB c = cell_type_color(types[i]);
            cairo_set_source_rgba(cr, c.r, c.g, c.b, 0.80);
            cairo_arc(cr, lx, ly + i * 36, 8, 0, 2 * M_PI);
            cairo_fill(cr);
            cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
            cairo_move_to(cr, lx + 18, ly + i * 36 + 7);
            cairo_show_text(cr, labels[i]);
        }
        cairo_set_font_size(cr, 16);
        cairo_set_source_rgb(cr, 0.4, 0.3, 0.5);
        cairo_move_to(cr, lx, ly + 120);
        cairo_show_text(cr, "Node size \xe2\x88\x9d log(member count)");
        cairo_move_to(cr, lx, ly + 142);
        cairo_show_text(cr, "Edge thickness \xe2\x88\x9d log(transition count)");

        #undef RG_MAP_X
        #undef RG_MAP_Y

        cairo_surface_write_to_png(sf, "tree_rg_collapsed.png");
        cairo_destroy(cr);
        cairo_surface_destroy(sf);
    }

    /* ── RENDER 4: Combined Side-by-Side ──────────────────────────── */
    printf("  Rendering tree_combined.png...\n");
    {
        int comb_w = IMG_W * 2;  /* 9600 × 2700 */
        int comb_h = IMG_H;
        cairo_surface_t *sf = cairo_image_surface_create(
            CAIRO_FORMAT_ARGB32, comb_w, comb_h);
        cairo_t *cr = cairo_create(sf);

        cairo_set_source_rgb(cr, BG_R, BG_G, BG_B);
        cairo_paint(cr);
        cairo_set_line_cap(cr, CAIRO_LINE_CAP_ROUND);
        cairo_set_antialias(cr, CAIRO_ANTIALIAS_BEST);

        /* Divider line */
        cairo_set_source_rgba(cr, 0.3, 0.2, 0.4, 0.3);
        cairo_set_line_width(cr, 2.0);
        cairo_move_to(cr, IMG_W, 0);
        cairo_line_to(cr, IMG_W, comb_h);
        cairo_stroke(cr);

        /* LEFT PANEL: Cell type overlay */
        draw_tree_edges(cr, draw, n_draw, max_freq_log, 1.0,
                        off_x, off_y, scale, xmin, ymax);
        draw_cell_type_dots(cr, off_x, off_y, scale, xmin, ymax, 2.5);

        /* Left panel legend */
        {
            cairo_select_font_face(cr, "sans-serif",
                CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
            cairo_set_font_size(cr, 36);
            cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
            cairo_move_to(cr, 50, 55);
            cairo_show_text(cr, "Cell Type Overlay");

            cairo_set_font_size(cr, 22);
            const char *ll[] = {"Branch", "Pure-even", "Pure-odd"};
            int tt[] = {CELL_BRANCH, CELL_PURE_EVEN, CELL_PURE_ODD};
            double lx = 50, ly = comb_h - 150;
            for (int i = 0; i < 3; i++) {
                RGB c = cell_type_color(tt[i]);
                cairo_set_source_rgb(cr, c.r, c.g, c.b);
                cairo_arc(cr, lx, ly + i * 34, 8, 0, 2 * M_PI);
                cairo_fill(cr);
                cairo_move_to(cr, lx + 18, ly + i * 34 + 7);
                cairo_show_text(cr, ll[i]);
            }
        }

        /* RIGHT PANEL: RG collapsed */
        double roff_x = off_x + IMG_W;  /* shift right by one panel width */
        #define COMB_RG_X(wx) (roff_x + ((wx) - xmin) * scale)
        #define COMB_RG_Y(wy) (off_y + (ymax - (wy)) * scale)

        /* Ghost tree edges */
        draw_tree_edges(cr, draw, n_draw, max_freq_log, 0.12,
                        roff_x, off_y, scale, xmin, ymax);

        /* Transition edges */
        double max_trans_log2 = log10((double)max_trans_count + 1.0);
        for (int i = 0; i < n_trans; i++) {
            int cf = trans_arr[i].from;
            int ct = trans_arr[i].to;
            if (cell_members[cf] == 0 || cell_members[ct] == 0) continue;

            double t = log10((double)trans_arr[i].count + 1.0) / (max_trans_log2 > 0 ? max_trans_log2 : 1.0);
            double lw = 0.3 + 3.0 * t;

            cairo_set_line_width(cr, lw);
            cairo_set_source_rgba(cr, 0.3, 0.3, 0.5, 0.15 + 0.35 * t);
            cairo_move_to(cr, COMB_RG_X(cell_cx[cf]), COMB_RG_Y(cell_cy[cf]));
            cairo_line_to(cr, COMB_RG_X(cell_cx[ct]), COMB_RG_Y(cell_cy[ct]));
            cairo_stroke(cr);
        }

        /* Cell supernodes */
        for (int i = 0; i < GRID_SIZE; i++) {
            if (cell_members[i] == 0) continue;
            double r = 2.0 + 3.0 * log10((double)cell_members[i] + 1.0);
            RGB col = cell_type_color(cell_type[i]);
            cairo_set_source_rgba(cr, col.r, col.g, col.b, 0.80);
            cairo_arc(cr, COMB_RG_X(cell_cx[i]), COMB_RG_Y(cell_cy[i]),
                      r, 0, 2 * M_PI);
            cairo_fill(cr);
            cairo_set_source_rgba(cr, 0.0, 0.0, 0.0, 0.30);
            cairo_set_line_width(cr, 0.5);
            cairo_arc(cr, COMB_RG_X(cell_cx[i]), COMB_RG_Y(cell_cy[i]),
                      r, 0, 2 * M_PI);
            cairo_stroke(cr);
        }
        #undef COMB_RG_X
        #undef COMB_RG_Y

        /* Right panel title */
        cairo_select_font_face(cr, "sans-serif",
            CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
        cairo_set_font_size(cr, 36);
        cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
        cairo_move_to(cr, IMG_W + 50, 55);
        cairo_show_text(cr, "RG Collapsed Graph");

        /* Right panel legend */
        {
            cairo_set_font_size(cr, 22);
            const char *ll[] = {"Branch cell", "Pure-even cell", "Pure-odd cell"};
            int tt[] = {CELL_BRANCH, CELL_PURE_EVEN, CELL_PURE_ODD};
            double lx = IMG_W + 50, ly = comb_h - 150;
            for (int i = 0; i < 3; i++) {
                RGB c = cell_type_color(tt[i]);
                cairo_set_source_rgba(cr, c.r, c.g, c.b, 0.80);
                cairo_arc(cr, lx, ly + i * 34, 8, 0, 2 * M_PI);
                cairo_fill(cr);
                cairo_set_source_rgb(cr, 0.1, 0.05, 0.2);
                cairo_move_to(cr, lx + 18, ly + i * 34 + 7);
                cairo_show_text(cr, ll[i]);
            }
        }

        /* Shared top bar */
        cairo_set_font_size(cr, 20);
        cairo_set_source_rgb(cr, 0.3, 0.2, 0.4);
        snprintf(subtitle, sizeof(subtitle),
                 "k=216 branch locus  |  %d trajectories, max start %lld  |  %d branch / %d pure-even / %d pure-odd  |  %d supernodes, %d transitions",
                 N, (long long)MAX_START, n_branch, n_pure_even, n_pure_odd,
                 n_supernodes, n_trans);
        cairo_move_to(cr, comb_w / 2 - 600, comb_h - 30);
        cairo_show_text(cr, subtitle);

        cairo_surface_write_to_png(sf, "tree_combined.png");
        cairo_destroy(cr);
        cairo_surface_destroy(sf);
    }

    /* ── Cleanup ──────────────────────────────────────────────────── */
    free(draw);
    free(starts);
    free(trans_arr);
    free(edge_ht);
    free(node_ht);
    free(cell_ht);
    free(children_arr);
    free(bfs_queue);
    free(trans_ht);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    printf("\nDone! (%.2fs total)\n", elapsed);
    printf("  tree_cell_type.png      — cell type overlay\n");
    printf("  tree_p_odd_heatmap.png  — p(odd) heatmap\n");
    printf("  tree_rg_collapsed.png   — RG collapsed graph\n");
    printf("  tree_combined.png       — side-by-side combined\n");

    return 0;
}
