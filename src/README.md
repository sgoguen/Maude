# Maude source architecture

A reading guide to the C++ implementation of the Maude interpreter, intended to
help someone understand the algebraic and rewriting machinery before attempting
a small, strongly typed reimplementation.

This is an orientation map, not a complete implementation specification. It is
based on the directory layout, all 24 component `Makefile.am` manifests, and
selected headers at the fork's December 2026 upstream baseline
([7119044](https://github.com/maude-lang/Maude/commit/7119044fa37f821b23f8047ef74957198b6c42dd)).
The grouping and proposed reading order below are explanatory, not official
upstream architectural boundaries.

## 1. Architecture at a glance

```mermaid
flowchart TD
    Main[Main: executable and prelude] --> Mixfix[Mixfix: language front end]
    Mixfix --> Parser[Parser: generalized syntax parsing]
    Mixfix --> Core[Core: modules, sorts, rewriting]
    Mixfix --> Higher[Higher: search, narrowing, verification]
    Mixfix --> Meta[Meta: reflective operations]
    Higher --> Core
    Higher --> Temporal[Temporal: automata and model checking]
    Higher --> Strategy[StrategyLanguage: controlled execution]
    Meta --> Higher
    Meta --> Core
    Core <--> Interface[Interface: symbols, terms, DAGs, automata]
    Interface <--> Theories[Free, Variable, ACU, AU, CUI, S, NA]
    Theories --> Persistent[ACU and AU persistent structures]
    Theories --> Core
    BuiltIn[BuiltIn: native operations] --> Theories
    ObjectSystem[ObjectSystem: external objects and messages] --> Core
    SMT[SMT: constraint-based search] --> Higher
```

This diagram illustrates major responsibilities and interactions, not every C++
include or link dependency. In particular, the core, theory implementations and
interfaces are mutually connected rather than strictly layered.

## 2. Shared engine and fundamental representations

| Directory | Responsibility | Suggested entry points |
| --- | --- | --- |
| [Interface](Interface/) | Abstract interfaces implemented by the different term theories: operator symbols, symbolic terms, runtime DAG nodes, matching and construction automata, and deferred matching/unification problems. Despite its name, this is not the user interface. | [symbol.hh](Interface/symbol.hh), [term.hh](Interface/term.hh), [dagNode.hh](Interface/dagNode.hh), [lhsAutomaton.hh](Interface/lhsAutomaton.hh), [rhsAutomaton.hh](Interface/rhsAutomaton.hh) |
| [Core](Core/) | Shared engine machinery: modules, sort hierarchy and sort constraints, equations and rules, substitutions, rewriting contexts, conditional evaluation infrastructure, unification coordination, memoization, memory management, and stack-machine execution. | [module.hh](Core/module.hh), [sort.hh](Core/sort.hh), [equation.hh](Core/equation.hh), [rule.hh](Core/rule.hh), [substitution.hh](Core/substitution.hh), [rewritingContext.hh](Core/rewritingContext.hh) |
| [Variable](Variable/) | Concrete representation of variables as symbols, terms and DAG nodes, including the left-hand-side automaton for variable matching. Variable bindings themselves are coordinated through Core. | [variableTerm.hh](Variable/variableTerm.hh), [variableDagNode.hh](Variable/variableDagNode.hh), [variableLhsAutomaton.hh](Variable/variableLhsAutomaton.hh) |
| [Utility](Utility/) | Shared implementation algorithms and data structures, including vectors, sets, graphs, union-find, binary decision diagrams (BDDs), integer constraint solving, word-equation algorithms and buffers. Not all of this is necessary for a minimal interpreter. | [unionFind.hh](Utility/unionFind.hh), [bdd.hh](Utility/bdd.hh), [diophantineSystem.hh](Utility/diophantineSystem.hh), [wordSystem.hh](Utility/wordSystem.hh) |

### Term versus DAG node

`Term` and `DagNode` are separate abstract classes. A term is a symbolic
representation suitable for analysis, variable indexing, and compilation of
patterns. A DAG (directed acyclic graph) node is a rewriting-time representation
that supports sharing subexpressions, flags, sort information and reduction.

See `Term::term2Dag` and `Term::compileLhs` in
[Interface/term.hh](Interface/term.hh), and `DagNode::reduce` in
[Interface/dagNode.hh](Interface/dagNode.hh).

`Core/RewritingContext` also derives from `Substitution`. Its header explicitly
describes this as a performance optimization: matches can reuse substitution
storage instead of allocating a fresh substitution each time. A functional
reference implementation need not make that same choice.

### Core reading map

| Area | Files to inspect |
| --- | --- |
| Signature and sorts | [module.hh](Core/module.hh), [sort.hh](Core/sort.hh), [sortTable.hh](Core/sortTable.hh), [connectedComponent.hh](Core/connectedComponent.hh), [sortConstraint.hh](Core/sortConstraint.hh) |
| Statements | [preEquation.hh](Core/preEquation.hh), [equation.hh](Core/equation.hh), [rule.hh](Core/rule.hh), [equationTable.hh](Core/equationTable.hh), [ruleTable.hh](Core/ruleTable.hh) |
| Pattern binding and conditions | [substitution.hh](Core/substitution.hh), [variableInfo.hh](Core/variableInfo.hh), [conditionFragment.hh](Core/conditionFragment.hh), [conditionState.hh](Core/conditionState.hh) |
| Rewriting and unification | [rewritingContext.hh](Core/rewritingContext.hh), [unificationContext.hh](Core/unificationContext.hh), [pendingUnificationStack.hh](Core/pendingUnificationStack.hh) |
| DAG lifetime and sharing | [dagRoot.hh](Core/dagRoot.hh), [rootContainer.hh](Core/rootContainer.hh), [memoryCell.hh](Core/memoryCell.hh), [memoryInfo.hh](Core/memoryInfo.hh), [hashConsSet.hh](Core/hashConsSet.hh) |
| Execution acceleration | [stackMachine.hh](Core/stackMachine.hh), [stackMachineRhsCompiler.hh](Core/stackMachineRhsCompiler.hh), [memoTable.hh](Core/memoTable.hh) |

## 3. Algebraic theories

A distinctive feature of Maude is that matching and rewriting can take place
modulo structural equations declared as operator attributes. For example,
associative-commutative matching must recognize rearranged and regrouped
arguments rather than requiring an identical syntactic tree.

The theory directories specialize the shared `Symbol`, `Term`, `DagNode`,
`LhsAutomaton` and `RhsAutomaton` abstractions where applicable.

| Directory | Responsibility | Suggested entry points |
| --- | --- | --- |
| [FreeTheory](FreeTheory/) | Free (syntactic) operator theory, with no special structural axioms on the operator. Implements ordinary application terms and DAG nodes, pattern matching, RHS construction and discrimination-net optimizations. User-defined equations can still rewrite free-theory terms. | [freeTerm.hh](FreeTheory/freeTerm.hh), [freeDagNode.hh](FreeTheory/freeDagNode.hh), [freeLhsAutomaton.hh](FreeTheory/freeLhsAutomaton.hh), [freeNet.hh](FreeTheory/freeNet.hh) |
| [ACU_Theory](ACU_Theory/) | Operators modulo associativity and commutativity (AC), optionally with a unit/identity (ACU). Handles multiset-like arguments, their normalization, matching, unification and RHS construction. | [ACU_Symbol.hh](ACU_Theory/ACU_Symbol.hh), [ACU_DagNode.hh](ACU_Theory/ACU_DagNode.hh), [ACU_LhsAutomaton.hh](ACU_Theory/ACU_LhsAutomaton.hh), [ACU_UnificationSubproblem2.hh](ACU_Theory/ACU_UnificationSubproblem2.hh) |
| [ACU_Persistent](ACU_Persistent/) | Efficient persistent red-black tree representation of argument–multiplicity pairs, used by ACU tree DAG nodes. This is storage infrastructure, not the ACU matching algorithm itself. | [ACU_Tree.hh](ACU_Persistent/ACU_Tree.hh), [ACU_RedBlackNode.hh](ACU_Persistent/ACU_RedBlackNode.hh) |
| [AU_Theory](AU_Theory/) | Associative operators (A), optionally with left, right or two-sided identity (AU variants); order matters because commutativity is not assumed. Supports sequence-like terms, normalization, matching and relevant unification machinery. | [AU_Symbol.hh](AU_Theory/AU_Symbol.hh), [AU_DagNode.hh](AU_Theory/AU_DagNode.hh), [AU_LhsAutomaton.hh](AU_Theory/AU_LhsAutomaton.hh) |
| [AU_Persistent](AU_Persistent/) | Persistent deque of ordered arguments, with constant-time copying as described in its header. Supports the optimized AU representation. | [AU_Deque.hh](AU_Persistent/AU_Deque.hh), [AU_StackNode.hh](AU_Persistent/AU_StackNode.hh) |
| [CUI_Theory](CUI_Theory/) | Binary operators with combinations of commutativity (C), left/right identity (U), and idempotence (I); the header explicitly enumerates these axioms. Does not supply the general associative theory. | [CUI_Symbol.hh](CUI_Theory/CUI_Symbol.hh), [CUI_LhsAutomaton.hh](CUI_Theory/CUI_LhsAutomaton.hh), [CUI_UnificationSubproblem.hh](CUI_Theory/CUI_UnificationSubproblem.hh) |
| [S_Theory](S_Theory/) | Specialized successor theory, supporting compact representations of iterated successor applications, with its own matching, sorting and rewriting behavior. | [S_Symbol.hh](S_Theory/S_Symbol.hh), [S_Term.hh](S_Theory/S_Term.hh), [S_DagNode.hh](S_Theory/S_DagNode.hh) |
| [NA_Theory](NA_Theory/) | Shared representation for non-algebraic built-in constants, as identified by the NA_Symbol header; supports native constant representations rather than ordinary constructor applications. | [NA_Symbol.hh](NA_Theory/NA_Symbol.hh), [NA_Term.hh](NA_Theory/NA_Term.hh), [NA_DagNode.hh](NA_Theory/NA_DagNode.hh) |

### Example: why separate theories?

Consider an operator `_+_` and a pattern `X + a`:

- In the free theory, `X + a` matches `b + a`, not `a + b`.
- With commutativity, both match with `X = b`.
- With associativity and commutativity, the same pattern can match a subgroup of
  a flattened multiset of arguments, subject to the declarations, sort
  constraints and matching context.
- With a unit, a variable may also be instantiated to the identity.

These distinctions affect matching, equality of representations, normalization,
unification and construction of results. Implementing them as a mere sorting
pass does not suffice for general pattern matching: variables may absorb
multiple arguments, and matching can have multiple solutions.

## 4. Search, strategies, and verification

| Directory | Responsibility | Suggested entry points |
| --- | --- | --- |
| [Higher](Higher/) | Higher-level engine algorithms: matching and rewrite search, rewrite sequence exploration, conditional fragments, state transition graphs, unification, narrowing, variants, variant unification/matching, and the integration of model checking with rewriting. | [rewriteSearchState.hh](Higher/rewriteSearchState.hh), [rewriteSequenceSearch.hh](Higher/rewriteSequenceSearch.hh), [stateTransitionGraph.hh](Higher/stateTransitionGraph.hh), [unificationProblem.hh](Higher/unificationProblem.hh), [variantSearch.hh](Higher/variantSearch.hh) |
| [StrategyLanguage](StrategyLanguage/) | Execution of the strategy language: rule application, sequential composition, choice, iteration, tests, subterm operations and strategy calls, plus the task/process machinery for fair and depth-first strategic search. Separates control over rule application from the rules themselves. | [strategyExpression.hh](StrategyLanguage/strategyExpression.hh), [applicationStrategy.hh](StrategyLanguage/applicationStrategy.hh), [strategicExecution.hh](StrategyLanguage/strategicExecution.hh), [strategicSearch.hh](StrategyLanguage/strategicSearch.hh) |
| [Temporal](Temporal/) | Temporal-logic formulas, automata constructions (including Büchi automata) and model-checking algorithms. Higher connects those algorithms to Maude's rewrite-state graph. | [logicFormula.hh](Temporal/logicFormula.hh), [buchiAutomaton2.hh](Temporal/buchiAutomaton2.hh), [modelChecker2.hh](Temporal/modelChecker2.hh) |
| [SMT](SMT/) | SMT-aware terms and symbolic rewrite search, including solver interface abstractions. Concrete CVC4/CVC5/Yices integration also appears in Mixfix. | [SMT_EngineWrapper.hh](SMT/SMT_EngineWrapper.hh), [SMT_RewriteSearchState.hh](SMT/SMT_RewriteSearchState.hh), [SMT_RewriteSequenceSearch.hh](SMT/SMT_RewriteSequenceSearch.hh) |

## 5. Language surface, reflection, and integration

| Directory | Responsibility | Suggested entry points |
| --- | --- | --- |
| [Parser](Parser/) | Generalized Earley–Leo-style context-free parsing with Maude-specific precedence/gather constraints and bubble extensions. This is the parsing algorithm used by the richer language front end. | [parser.hh](Parser/parser.hh), [parser.cc](Parser/parser.cc) |
| [Mixfix](Mixfix/) | The main language-facing layer: lexer and command/module grammar, user-declared mixfix syntax, module imports and parameterization, views and renamings, object-oriented syntax transformations, pretty-printing, interpreter commands, and elaboration into runtime entities. | [interpreter.hh](Mixfix/interpreter.hh), [mixfixModule.hh](Mixfix/mixfixModule.hh), [mixfixParser.hh](Mixfix/mixfixParser.hh), [importModule.hh](Mixfix/importModule.hh), [view.hh](Mixfix/view.hh), [modules.yy](Mixfix/modules.yy) |
| [Meta](Meta/) | Reflective metalevel operations: represent modules and terms as data, lift/lower between ordinary and metalevel representations, and expose rewriting, matching, unification, search and other interpreter operations to Maude-level programs. Also manages metalevel caches and interpreter objects. | [metaLevel.hh](Meta/metaLevel.hh), [metaModule.hh](Meta/metaModule.hh), [metaApply.cc](Meta/metaApply.cc), [metaMatch.cc](Meta/metaMatch.cc), [metaUp.cc](Meta/metaUp.cc), [metaDown.cc](Meta/metaDown.cc) |
| [BuiltIn](BuiltIn/) | Native implementations of commonly used operations: arithmetic, strings, floats, equality, sort tests, branching, random operations, counters and matrices. These are engine-level implementations, distinct from the Maude declarations in the prelude. | [numberOpSymbol.hh](BuiltIn/numberOpSymbol.hh), [stringOpSymbol.hh](BuiltIn/stringOpSymbol.hh), [equalitySymbol.hh](BuiltIn/equalitySymbol.hh) |
| [ObjectSystem](ObjectSystem/) | Execution support for object/message configurations and integration with external facilities such as files, sockets, streams, processes, time and random-number generators. Object-oriented declaration transformations also live in Mixfix; this folder is not the entirety of Maude's object-oriented language. | [configSymbol.hh](ObjectSystem/configSymbol.hh), [objectSystemRewritingContext.hh](ObjectSystem/objectSystemRewritingContext.hh), [externalObjectManagerSymbol.hh](ObjectSystem/externalObjectManagerSymbol.hh) |
| [IO_Stuff](IO_Stuff/) | Interpreter I/O management, line wrapping and directory handling. Mostly host-environment integration, not the rewriting semantics. | [IO_Manager.hh](IO_Stuff/IO_Manager.hh), [autoWrapBuffer.hh](IO_Stuff/autoWrapBuffer.hh) |
| [FullCompiler](FullCompiler/) | Optional experimental compilation to C++ and associated runtime support. The build wraps the libraries in `BUILD_COMPILER`; [configure.ac](../configure.ac) defaults the experimental compiler to disabled. Distinct from internal matching/RHS compilation and stack-machine execution used elsewhere. | [compilationContext.hh](FullCompiler/compilationContext.hh), [runtime.hh](FullCompiler/runtime.hh), [Makefile.am](FullCompiler/Makefile.am) |
| [Main](Main/) | Executable entry point and shipped Maude-language modules, including the prelude, model checker, SMT and external-object modules. The build manifest shows how component libraries are linked together. | [main.cc](Main/main.cc), [prelude.maude](Main/prelude.maude), [model-checker.maude](Main/model-checker.maude), [Makefile.am](Main/Makefile.am) |

## 6. A practical path through the engine

For a first read-through, follow one small example through the following
conceptual stages. This is a suggested trace, not a verified exact call stack.

1. **Declaration:** inspect how a module's sorts, operators and equations are
   elaborated in Mixfix and stored in Core.
2. **Representation:** inspect Interface's `Term` and `DagNode`, then their
   FreeTheory and Variable implementations.
3. **Pattern:** read the LHS automaton abstractions and free-theory matching,
   alongside Core's substitution representation.
4. **Result:** inspect the RHS automaton and builders.
5. **Reduction:** follow `DagNode::reduce`, the equation table, and the
   rewriting context. Distinguish equational reduction from rewrite-rule
   application.
6. **Generalization:** explore the theory-specific normalization and matching
   algorithms in AU, ACU and CUI.
7. **Analysis:** follow Higher's search state and sequence search to see how one
   step becomes a graph of possible executions.

## 7. Suggested scope for a typed functional reference implementation

The aim of a small reference implementation could be readable, testable
semantics, rather than source-level or performance equivalence to the C++
engine. The following milestones are a proposal, not a claim about the order
in which Maude itself was implemented.

| Milestone | Implement | Defer initially |
| --- | --- | --- |
| 1. First-order rewriting | Immutable terms, variables, substitutions, free matching, rule application at a position | Mixfix, sharing, memoization, native code generation |
| 2. Typed signatures | Sorts, operator declarations, arity, then subsort checking | Full membership equational logic and overloaded mixfix parsing |
| 3. Executable equations | Oriented equations, normalization with an explicit step bound, conditional equations | Specialized compiled automata and production optimization |
| 4. Rewrite logic | Separate equations from transition rules; enumerate successors and explore state graphs | Strategies, temporal model checking, external objects |
| 5. Equational attributes | A, C, identity; then combined AC/ACU and AU matching, with multiple solutions | Persistent red-black tree/deque optimizations until profiling justifies them |
| 6. Advanced reasoning | Unification, narrowing, parameterized modules, views, reflection or strategies, depending on research goals | Feature parity until the target subset is specified |

For example, model a first-order term as a discriminated union such as
`Var of VariableId | App of OperatorId * Term list`. An operator signature and
substitution should be separate explicit data types. Simple immutable trees
are a fine starting point; DAG sharing and hash-consing can be introduced after
the initial semantics and invariants are understood.

Keep matching (instantiate pattern variables against a subject) distinct from
unification (solve for compatible substitutions of terms), and keep equation
normalization distinct from transition exploration. An executable rewriting
engine alone does not establish termination, confluence or coherence; those
properties must be stated as assumptions or separately checked.

A useful validation strategy would be to generate small, well-sorted terms
and compare normalization and successor sets against Maude on the supported
subset. Tests for matching soundness, substitution application, term
well-sortedness, and invariance under supported algebraic attributes would
complement that differential testing. Matching completeness needs its own
tests or proof; getting only one valid match is not sufficient in general.

## References

- [Source build manifest](Makefile.am) — lists all 24 main source components.
- Individual component `Makefile.am` files — source and header inventories.
- [Build configuration](../configure.ac) — optional components and compiler flag.
- [Test suite](../tests/) — existing regression tests and examples.
- [Official Maude manual](https://maude.cs.illinois.edu/manual/) — language
  semantics and behavior, complementary to the implementation map.
