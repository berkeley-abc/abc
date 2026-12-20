#include "global.h"

#include "cadical.hpp"
#include "tracer.hpp"

#include <cstdlib>
#include <cstring>

ABC_NAMESPACE_IMPL_START

namespace CaDiCaL {

struct Wrapper : Learner, Terminator {

  Solver *solver;
  struct {
    void *state;
    int (*function) (void *);
  } terminator;

  struct {
    void *state;
    int max_length;
    int *begin_clause, *end_clause, *capacity_clause;
    void (*function) (void *, int *);
  } learner;

  bool terminate () {
    if (!terminator.function)
      return false;
    return terminator.function (terminator.state);
  }

  bool learning (int size) {
    if (!learner.function)
      return false;
    return size <= learner.max_length;
  }

  void learn (int lit) {
    if (learner.end_clause == learner.capacity_clause) {
      size_t count = learner.end_clause - learner.begin_clause;
      size_t size = count ? 2 * count : 1;
      learner.begin_clause =
          (int *) realloc (learner.begin_clause, size * sizeof (int));
      learner.end_clause = learner.begin_clause + count;
      learner.capacity_clause = learner.begin_clause + size;
    }
    *learner.end_clause++ = lit;
    if (lit)
      return;
    learner.function (learner.state, learner.begin_clause);
    learner.end_clause = learner.begin_clause;
  }

  Wrapper () : solver (new Solver ()) {
    memset (&terminator, 0, sizeof terminator);
    memset (&learner, 0, sizeof learner);
  }

  ~Wrapper () {
    terminator.function = 0;
    if (learner.begin_clause)
      free (learner.begin_clause);
    delete solver;
  }
};

} // namespace CaDiCaL

ABC_NAMESPACE_IMPL_END

#include "ccadical.h"

ABC_NAMESPACE_IMPL_START

using namespace CaDiCaL;

// Forward borrowed proof data to the C client during each callback.
namespace {
struct CallbackTracer : Tracer {
  void *state;
  ccadical_proof_event emit;

  CallbackTracer (void *s, ccadical_proof_event e) : state (s), emit (e) {}

  void add_original_clause (int64_t id, bool, const std::vector<int> &c,
                            bool restored) override {
    if (!restored)
      emit (state, CCADICAL_ORIGINAL, id, c.size (), c.data (), 0, nullptr);
  }

  void add_derived_clause (int64_t id, bool, int witness,
                           const std::vector<int> &c,
                           const std::vector<int64_t> &h) override {
    emit (state, witness ? CCADICAL_UNSUPPORTED : CCADICAL_DERIVED, id,
          c.size (), c.data (), h.size (), h.data ());
  }

  void add_assumption_clause (int64_t id, const std::vector<int> &c,
                              const std::vector<int64_t> &h) override {
    emit (state, CCADICAL_ASSUMPTION, id, c.size (), c.data (), h.size (),
          h.data ());
  }

  void conclude_unsat (ConclusionType,
                       const std::vector<int64_t> &ids) override {
    emit (state, CCADICAL_CONCLUSION, ids.size () == 1 ? ids[0] : 0,
          0, nullptr, 0, nullptr);
  }
};
} // namespace

/**Function*************************************************************

  Synopsis    [Connects a C proof receiver to a CaDiCaL solver.]

  Description [Requests resolution hints for derived and assumption clauses.
  The solver owns the tracer. The client retains ownership of its state.]

  SideEffects [Registers the tracer for the lifetime of the solver.]

  SeeAlso     [ccadical_release]

***********************************************************************/
void ccadical_connect_proof (CCaDiCaL *wrapper, void *state,
                             ccadical_proof_event emit) {
  ((Wrapper *) wrapper)->solver->connect_proof_tracer (
      new CallbackTracer (state, emit), true, false);
}

const char *ccadical_signature (void) { return Solver::signature (); }

CCaDiCaL *ccadical_init (void) { return (CCaDiCaL *) new Wrapper (); }

void ccadical_release (CCaDiCaL *wrapper) { delete (Wrapper *) wrapper; }

void ccadical_constrain (CCaDiCaL *wrapper, int lit) {
  ((Wrapper *) wrapper)->solver->constrain (lit);
}

int ccadical_constraint_failed (CCaDiCaL *wrapper) {
  return ((Wrapper *) wrapper)->solver->constraint_failed ();
}

void ccadical_set_option (CCaDiCaL *wrapper, const char *name, int val) {
  ((Wrapper *) wrapper)->solver->set (name, val);
}

void ccadical_limit (CCaDiCaL *wrapper, const char *name, int val) {
  ((Wrapper *) wrapper)->solver->limit (name, val);
}

int ccadical_get_option (CCaDiCaL *wrapper, const char *name) {
  return ((Wrapper *) wrapper)->solver->get (name);
}

void ccadical_add (CCaDiCaL *wrapper, int lit) {
  ((Wrapper *) wrapper)->solver->add (lit);
}

void ccadical_assume (CCaDiCaL *wrapper, int lit) {
  ((Wrapper *) wrapper)->solver->assume (lit);
}

int ccadical_solve (CCaDiCaL *wrapper) {
  return ((Wrapper *) wrapper)->solver->solve ();
}

int ccadical_simplify (CCaDiCaL *wrapper) {
  return ((Wrapper *) wrapper)->solver->simplify ();
}

int ccadical_simplify_rounds (CCaDiCaL *wrapper, int rounds) {
  return ((Wrapper *) wrapper)->solver->simplify (rounds);
}

int ccadical_val (CCaDiCaL *wrapper, int lit) {
  return ((Wrapper *) wrapper)->solver->val (lit);
}

int ccadical_failed (CCaDiCaL *wrapper, int lit) {
  return ((Wrapper *) wrapper)->solver->failed (lit);
}

void ccadical_print_statistics (CCaDiCaL *wrapper) {
  ((Wrapper *) wrapper)->solver->statistics ();
}

void ccadical_terminate (CCaDiCaL *wrapper) {
  ((Wrapper *) wrapper)->solver->terminate ();
}

int64_t ccadical_active (CCaDiCaL *wrapper) {
  return ((Wrapper *) wrapper)->solver->active ();
}

int64_t ccadical_irredundant (CCaDiCaL *wrapper) {
  return ((Wrapper *) wrapper)->solver->irredundant ();
}

int ccadical_fixed (CCaDiCaL *wrapper, int lit) {
  return ((Wrapper *) wrapper)->solver->fixed (lit);
}

void ccadical_set_terminate (CCaDiCaL *ptr, void *state,
                             int (*terminate) (void *)) {
  Wrapper *wrapper = (Wrapper *) ptr;
  wrapper->terminator.state = state;
  wrapper->terminator.function = terminate;
  if (terminate)
    wrapper->solver->connect_terminator (wrapper);
  else
    wrapper->solver->disconnect_terminator ();
}

void ccadical_set_learn (CCaDiCaL *ptr, void *state, int max_length,
                         void (*learn) (void *state, int *clause)) {
  Wrapper *wrapper = (Wrapper *) ptr;
  wrapper->learner.state = state;
  wrapper->learner.max_length = max_length;
  wrapper->learner.function = learn;
  if (learn)
    wrapper->solver->connect_learner (wrapper);
  else
    wrapper->solver->disconnect_learner ();
}

void ccadical_freeze (CCaDiCaL *ptr, int lit) {
  ((Wrapper *) ptr)->solver->freeze (lit);
}

void ccadical_melt (CCaDiCaL *ptr, int lit) {
  ((Wrapper *) ptr)->solver->melt (lit);
}

int ccadical_frozen (CCaDiCaL *ptr, int lit) {
  return ((Wrapper *) ptr)->solver->frozen (lit);
}

int ccadical_trace_proof (CCaDiCaL *ptr, FILE *file, const char *path) {
  return ((Wrapper *) ptr)->solver->trace_proof (file, path);
}

void ccadical_close_proof (CCaDiCaL *ptr) {
  ((Wrapper *) ptr)->solver->close_proof_trace ();
}

void ccadical_conclude (CCaDiCaL *ptr) {
  ((Wrapper *) ptr)->solver->conclude ();
}

int ccadical_vars (CCaDiCaL *ptr) {
  return ((Wrapper *) ptr)->solver->vars ();
}

int ccadical_declare_more_variables (CCaDiCaL *ptr, int number_of_vars) {
  return ((Wrapper *) ptr)->solver->declare_more_variables (number_of_vars);
}

int ccadical_declare_one_more_variable (CCaDiCaL *ptr) {
  return ((Wrapper *) ptr)->solver->declare_one_more_variable ();
}

void ccadical_phase (CCaDiCaL *wrapper, int lit) {
  ((Wrapper *) wrapper)->solver->phase (lit);
}

void ccadical_unphase (CCaDiCaL *wrapper, int lit) {
  ((Wrapper *) wrapper)->solver->unphase (lit);
}

void ccadical_resize(CCaDiCaL *ptr, int min_max_var) {
  ((Wrapper *) ptr)->solver->resize(min_max_var);
}

int ccadical_is_inconsistent(CCaDiCaL *ptr) {
  return ((Wrapper *) ptr)->solver->inconsistent ();
}

int ccadical_clauses(CCaDiCaL *ptr) {
  return ((Wrapper *) ptr)->solver->clauses ();
}

// Returns the number of active clauses without narrowing.
// Counts original and learned clauses currently retained.
// See also: ccadical_clauses
int64_t ccadical_live_clauses(CCaDiCaL *ptr) {
  Solver *solver = ((Wrapper *) ptr)->solver;
  return solver->irredundant () + solver->redundant ();
}

int ccadical_conflicts(CCaDiCaL *ptr) {
  return ((Wrapper *) ptr)->solver->conflicts ();
}

int ccadical_learned(CCaDiCaL *ptr) {
  return ((Wrapper *) ptr)->solver->learned ();
}

ABC_NAMESPACE_IMPL_END
