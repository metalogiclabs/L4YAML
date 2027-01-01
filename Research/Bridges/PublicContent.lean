import Research.Bridges.MeaningFlow
import Research.LinkRepair

open L4YAML L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.TokenGrammar.MeaningFlow
open L4YAML.Proofs.Serialization.TokenEvents
open LinkRepair
namespace P1

abbrev Table := Array (String × YamlValue)
abbrev History := List (String × YamlValue)
open YamlValue
private lemma array_footprint {α : Type} [SizeOf α] (xs : Array α) :
    sizeOf xs = 1 + sizeOf xs.toList := by cases xs; rfl

mutual
  theorem tables (v : YamlValue) (t : Table) (h : History) :
      v.resolveAliasesOrdered t h = v.resolveAliasesOrdered #[] h := by
    cases v with
    | scalar s => simp only [YamlValue.resolveAliasesOrdered]
    | alias n => simp only [YamlValue.resolveAliasesOrdered]
    | sequence sty xs tag anc =>
      simp only [YamlValue.resolveAliasesOrdered, tableList xs.toList t h]
    | mapping sty xs tag anc =>
      simp only [YamlValue.resolveAliasesOrdered, tablePairs xs.toList t h]
  termination_by sizeOf v
  decreasing_by all_goals simp [array_footprint] <;> omega

  theorem tableList (xs : List YamlValue) (t : Table) (h : History) :
      resolveAliasesOrdered.goList t xs h = resolveAliasesOrdered.goList #[] xs h := by
    cases xs with
    | nil => simp only [resolveAliasesOrdered.goList]
    | cons v vs =>
      simp only [resolveAliasesOrdered.goList, tables v t h,
        tableList vs t (v.resolveAliasesOrdered #[] h).2]
  termination_by sizeOf xs
  decreasing_by all_goals simp <;> omega

  theorem tablePairs (xs : List (YamlValue × YamlValue)) (t : Table) (h : History) :
      resolveAliasesOrdered.goPairs t xs h = resolveAliasesOrdered.goPairs #[] xs h := by
    cases xs with
    | nil => simp only [resolveAliasesOrdered.goPairs]
    | cons pair rest =>
      obtain ⟨k,v⟩ := pair
      simp only [resolveAliasesOrdered.goPairs, tables k t h,
        tables v t (k.resolveAliasesOrdered #[] h).2,
        tablePairs rest t (v.resolveAliasesOrdered #[] (k.resolveAliasesOrdered #[] h).2).2]
  termination_by sizeOf xs
  decreasing_by all_goals simp <;> omega
end
#print axioms tables

abbrev View := Array Directive × YamlValue

def content (a : View) : YamlDocument :=
  { directives := a.1, value := (a.2.resolveAliasesOrdered #[] []).1.stripAnchors }
def targets (a : View) := reference [] (sites a.2 [])
def observe (r : Result) := (r.1.toList,r.2)

def interpret (xs : List View) := (xs.map content, xs.map targets)

theorem via_raw (ds : Docs) (clean : ∀ d ∈ ds.toList, Plain d) :
    observe (repair ds) = interpret (ds.toList.map rawView) := by
  have h : ∀ d ∈ ds.toList, d.compose = content (rawView d) := by
    intro d hd
    obtain ⟨hc,hn⟩ := clean d hd
    simp only [rawView,YamlDocument.compose,content,tables d.value d.anchors [],hc,hn]
  have eq := funext links_correct
  simp only [observe, repair, interpret, Array.toList_map, List.map_map, eq]
  apply Prod.ext
  · apply List.map_congr_left
    intro d hd
    exact h d hd
  · rfl

/-- Characterization for ordered document contents and alias links.
The grammar alone assigns the lists, even when no reader is supplied. -/
def Reads (ts : Toks) (ds : List YamlDocument) : Prop :=
  Assigned ts (denotation ts) .initial 1 (ts.size-1) ds

def CorrectResult (ts : Toks) (r : Result) : Prop :=
  (∃ ds, Reads ts ds) ∧
  ∀ ds, Reads ts ds → observe r = interpret (ds.map rawView)

theorem from_tokens (ts : Toks) (hg : TokenGrammar ts) (hw : TokenStateOk ts)
    (raw : Docs) (hr : parseStream ts = .ok raw) :
    CorrectResult ts (repair raw) := by
  obtain ⟨_,ds,_,_,ha⟩ := some_reading ts hg hw
  refine ⟨⟨ds,ha⟩,?_⟩
  intro refs h
  obtain ⟨actual,hactual,eq⟩ := every_reading hg hw h
  have e := Except.ok.inj (hactual.symm.trans hr)
  subst actual
  exact (via_raw raw (metadata ts hg hw hr)).trans (congrArg interpret eq)

theorem agreement {ts : Toks} {r s : Result} (hr : CorrectResult ts r) (hs : CorrectResult ts s) :
    observe r = observe s := by
  obtain ⟨ds,h⟩ := hr.1
  exact (hr.2 ds h).trans (hs.2 ds h).symm
#print axioms from_tokens
#print axioms agreement
end P1
