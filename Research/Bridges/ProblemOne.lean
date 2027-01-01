import Research.Bridges.MutantCases
import Tests.Guards.Proofs.Section77
import L4YAML.Proofs.Completeness
import L4YAML.Proofs.Serialization.TokenEvents

open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.Section77
open L4YAML.Scanner
namespace L4YAML.Proofs.TokenGrammar


open MeaningFlow
namespace DocumentContent

def Spec (p : String → Except ScanError LinkRepair.Result) : Prop :=
  ∀ x r, p x = .ok r →
    ∃ ts, scanFiltered x = .ok ts ∧ TraceOf x (tokenEvents ts) ∧ P1.CorrectResult ts r

theorem content : Spec LinkRepair.graphParse := by
  intro x r hrp
  have hp : parseYaml x = .ok r.1 := by rw [← LinkRepair.projection,hrp]
  obtain ⟨hl,hw⟩ := (parse_iff_grammar x).mp ⟨r.1,hp⟩
  have g := iffGap_of_leaves scans shapeProps shapeBlocks shape
      L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal x
  obtain ⟨tokens,hc⟩ := g.scans hl hw
  let ts := tokens.filter fun t => t.val != .placeholder
  have hf : scanFiltered x = .ok ts := by simp [scanFiltered,hc,ts]
  obtain ⟨B,BF,gt⟩ := g.trace tokens hc (.inl ⟨r.1,hp⟩)
  have ht : TraceOf x (tokenEvents ts) := by
    dsimp only [ts]
    rw [tokenEvents_filter_placeholder]
    exact scan_trace_of_gap x tokens gt hc
  have hg := g.shape hl hw ts hf
  obtain ⟨raw,ds,hr,_,_⟩ := some_reading ts hg (hw _ ht)
  simp [LinkRepair.graphParse,parseYamlRaw,hf,hr] at hrp
  subst r
  exact ⟨ts,hf,ht,P1.from_tokens ts hg (hw _ ht) raw hr⟩

/-- Every grammar assignment gives the full public document array, in order.
No equality premise for a document reader and no metadata projection. -/
theorem public_content (x : String) (out : Array YamlDocument) (hp : parseYaml x = .ok out) :
    ∃ ts, scanFiltered x = .ok ts ∧ TraceOf x (tokenEvents ts) ∧
      (∃ ds, P1.Reads ts ds) ∧
      ∀ ds, P1.Reads ts ds → out = ((ds.map rawView).map P1.content).toArray := by
  rw [← LinkRepair.projection] at hp
  cases h : LinkRepair.graphParse x with
  | error e => rw [h] at hp; contradiction
  | ok r =>
    rw [h] at hp
    have eq : r.1 = out := Except.ok.inj hp
    subst out
    obtain ⟨ts,hf,ht,ha,hu⟩ := content x r h
    refine ⟨ts,hf,ht,ha,?_⟩
    intro ds hd
    have eq : r.1.toList = (ds.map rawView).map P1.content := congrArg Prod.fst (hu ds hd)
    simpa using congrArg List.toArray eq

theorem separates {p q} (hp : Spec p) (hq : Spec q) {x r s}
    (ha : p x = .ok r) (hb : q x = .ok s) : P1.observe r = P1.observe s := by
  obtain ⟨t,ht,_,hr⟩ := hp x r ha
  obtain ⟨u,hu,_,hs⟩ := hq x s hb
  have eq := Except.ok.inj (ht.symm.trans hu)
  subst u
  exact P1.agreement hr hs

theorem rejects_all (i : Fin 13) : ¬ Spec (MutantCases.mutant i) := by
  intro h
  exact MutantCases.reject i (fun _ _ _ ha hb => separates content h ha hb)

#print axioms rejects_all
#print axioms content
#print axioms public_content
#print axioms separates
end DocumentContent
end L4YAML.Proofs.TokenGrammar
