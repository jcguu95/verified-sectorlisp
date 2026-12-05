/* Exercise the pinned upstream implementation, including its complete Eval GC epilogue. */
#include <assert.h>
#define main sectorlisp_repl_main
#include "../upstream/lisp.c"
#undef main

static int quote(int x) { return Cons(kQuote, Cons(x, 0)); }
static int call2(int fn, int x, int y) { return Cons(fn, Cons(x, Cons(y, 0))); }
static int call1(int fn, int x) { return Cons(fn, Cons(x, 0)); }
static int lambda1(int variable, int body) {
  return Cons(102, Cons(Cons(variable, 0), Cons(body, 0)));
}
static int alias_expression(void) {
  int x = 100, lambda = 102, a = 104;
  int body = call2(kCons, x, call2(kCons, x, quote(0)));
  int fn = Cons(lambda, Cons(Cons(x, 0), Cons(body, 0)));
  return Cons(fn, Cons(call2(kCons, quote(a), quote(0)), 0));
}
int main(void) {
  int i, mark, before, after, pair, root, b, c, left, right;
  int snapshot[256], source_b, words;
  for (i = 0; i < sizeof(S); ++i) M[i] = S[i];
  cx = 0;
  mark = cx;
  pair = Cons(kT, 0);
  root = Cons(pair, Cons(pair, 0));
  before = Car(root) == Car(Cdr(root));
  b = cx;
  root = Gc(root, mark, mark - b);
  c = cx;
  while (c < b) M[--mark] = M[--b];
  cx = mark;
  left = Car(root); right = Car(Cdr(root));
  after = left == right;
  assert(before && !after);
  assert(Car(left) == kT && Car(right) == kT);
  assert(Cdr(left) == 0 && Cdr(right) == 0);
  printf("direct GC: EQ aliases before=%d after=%d; tree contents preserved\n", before, after);

  cx = 0;
  root = Eval(alias_expression(), 0);
  left = Car(root); right = Car(Cdr(root));
  assert(left != right);
  assert(Car(left) == 104 && Car(right) == 104);
  assert(Cdr(left) == 0 && Cdr(right) == 0);
  printf("actual Eval: returned ((A) (A)); car/cadr identity equal=%d\n", left == right);

  cx = 0;
  root = call1(lambda1(106, call2(kEq, call1(kCar, 106),
             call1(kCar, call1(kCdr, 106)))), alias_expression());
  assert(Eval(root, 0) == 0);
  printf("Lisp observation: EQ of returned aliases = NIL\n");
  cx = 0;
  root = call1(lambda1(100, call2(kEq, 100, 100)),
               call2(kCons, quote(104), quote(0)));
  assert(Eval(root, 0) == kT);
  printf("Lisp control: EQ X X before result escape = T\n");

  /* Old cells lie at/above the saved negative allocation mark in the C layout. */
  cx = 0;
  pair = Cons(kT, 0);
  mark = cx;
  root = Cons(pair, Cons(pair, 0));
  b = cx;
  root = Gc(root, mark, mark - b);
  c = cx;
  while (c < b) M[--mark] = M[--b];
  cx = mark;
  assert(Car(root) == pair && Car(Cdr(root)) == pair);
  printf("old-region control: old aliases retain identity\n");
  /* A five-cell shared DAG expands to 31 copied cells. The relocation
     destination overlaps the scratch source; every word must match its snapshot. */
  cx = 0;
  mark = cx;
  root = kT;
  for (i = 0; i < 5; ++i) root = Cons(root, root);
  b = cx;
  root = Gc(root, mark, mark - b);
  c = cx;
  source_b = b;
  words = b - c;
  assert(words == 62 && words > -source_b);
  for (i = 0; i < words; ++i) snapshot[i] = M[source_b - i - 1];
  while (c < b) M[--mark] = M[--b];
  cx = mark;
  for (i = 0; i < words; ++i) assert(M[-i - 1] == snapshot[i]);
  assert(root == -62 && cx == -62);
  pair = root;
  for (i = 0; i < 5; ++i) pair = Car(pair);
  assert(pair == kT);
  printf("overlap control: 5 input cells -> 31 copied cells; 62 words match source snapshot\n");
  return 0;
}
