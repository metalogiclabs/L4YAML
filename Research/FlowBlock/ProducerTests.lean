module
public import Research.FlowBlock.Producer
public meta import Research.FlowBlock.Producer
public meta import Research.FlowBlock.ProofPacket
public meta import L4YAML.Scanner.Scanner
public meta import L4YAML.Proofs.Serialization.TokenEvents
public section
namespace FlowBlockResearch.ProducerTests
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TokenEvents
open OwnerWitness.P158 FlowBlockResearch.Producer
@[expose] def rows : List String :=
  ["[]: b", "{}: b", "[a]: b", "{a: b}: c", "[[a], {b: c}]: d",
   "[&x a, *x]: b", "[!t a]: b", "[&x !t a, *x]: b", "[!t &x a, *x]: b",
   "[ 'a', \"b\" ]: c", "[[[[[[a]]]]]]: b"]
lemma rows_certified : (rows.all fun input => (List.range 64).any (keyWalkB input)) = true := by
  native_decide

/-- Every positive control consumes the GENERAL producer, with no supplied key. -/
lemma rows_produce (input : String) (hmem : input ∈ rows) :
    ∃ k base finish events sc, stateAt input (k+2) = some sc ∧
      ScannerSurfCorr sc finish ∧ TImplicitKey base finish events ∧
      goOut sc.tokens.toList [] = (events, []) ∧ base.chars <:+ input.toList := by
  have hrow := List.all_eq_true.mp rows_certified input hmem
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hrow
  obtain ⟨base,finish,events,sc,hs,hcorr,hkey,hgo,hbase⟩ := key_of_keyWalkB hk
  exact ⟨k,base,finish,events,sc,hs,hcorr,hkey,hgo,hbase⟩

/-- The actual anchor and alias survive the producer as the KEY's events. -/
lemma eventful_producer : ∃ base finish sc,
    stateAt "[&x a, *x]: b" 6 = some sc ∧ ScannerSurfCorr sc finish ∧
    TImplicitKey base finish [.defineAnchor "x",.useAlias "x"] := by
  obtain ⟨base,finish,events,sc,hs,hcorr,hkey,hgo,_⟩ :=
    key_of_keyWalkB (input := "[&x a, *x]: b") (k := 4) (by native_decide)
  have he : (match stateAt "[&x a, *x]: b" 6 with
    | some s => goOut s.tokens.toList [] | none => ([],[])) =
      ([Event.defineAnchor "x",Event.useAlias "x"],[]) := by native_decide
  rw [hs] at he
  have eventsEq : events = [.defineAnchor "x",.useAlias "x"] := congrArg Prod.fst (hgo.symm.trans he)
  subst events
  exact ⟨base,finish,sc,hs,hcorr,hkey⟩

/-- Scope controls: accepted top-level properties need a later-open producer;
multiline input and a missing/mismatched close cannot pass this first-open test. -/
lemma excluded_controls :
    (["&x [a]: b", "!t [a]: b", "[a,\n b]: c", "[a}: b", "[a: b"].all
      fun input => !((List.range 64).any (keyWalkB input))) = true := by native_decide

#print axioms rows_produce
#print axioms eventful_producer
end FlowBlockResearch.ProducerTests
