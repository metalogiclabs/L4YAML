import LinkRepair
import Order

namespace GraphContract
open L4YAML L4YAML.TokenParser LinkRepair

/-- Layer contract. The scanner and the individual document reader are
trusted here. No stream parser or forward binding table occurs on the
right. Errors are outside the content observation. -/
def Spec (p : String → Option Result) : Prop :=
  ∀ x r, p x = some r →
    ∃ ts st ds, Scanner.scanFiltered x = .ok ts ∧ Content.start ts = .ok st ∧
      Content.readings parseDocument st .initial ts.size = some ds ∧
      r.1.toList = ds.map YamlDocument.compose ∧ r.2 = ds.map specLinks

theorem original : Spec LinkRepair.get := by
  intro x r hp
  cases hs : Scanner.scanFiltered x with
  | error e => simp [LinkRepair.get,graphParse,parseYamlRaw,hs] at hp
  | ok ts =>
    cases hr : parseStream ts with
    | error e => simp [LinkRepair.get,graphParse,parseYamlRaw,hs,hr] at hp
    | ok raw =>
      simp [LinkRepair.get,graphParse,parseYamlRaw,hs,hr] at hp
      subst r
      change (Content.start ts >>= fun p => parseStreamLoop p #[] .initial ts.size) = .ok raw at hr
      cases h : Content.start ts with
      | error e => rw [h] at hr; contradiction
      | ok st =>
        rw [h] at hr
        change parseStreamLoop st #[] .initial ts.size = .ok raw at hr
        obtain ⟨ds,hd,ho⟩ := Content.order _ _ _ _ _ hr
        have he : links = specLinks := funext links_correct
        exact ⟨ts,st,ds,rfl,h,hd,by simp [repair,ho],by simp [repair,ho,he]⟩

theorem unique {p q : String → Option Result} (hp : Spec p) (hq : Spec q)
    {x : String} {r s : Result} (hr : p x = some r) (hs : q x = some s) :
    r.1.toList = s.1.toList ∧ r.2 = s.2 := by
  obtain ⟨t,u,d,ht,hu,hd,h1,h2⟩ := hp x r hr
  obtain ⟨v,w,f,hv,hw,hf,k1,k2⟩ := hq x s hs
  have tv := Except.ok.inj (ht.symm.trans hv)
  subst v
  have uw := Except.ok.inj (hu.symm.trans hw)
  subst w
  have df := Option.some.inj (hd.symm.trans hf)
  subst f
  exact ⟨h1.trans k1.symm,h2.trans k2.symm⟩

/-- Two mutations invisible to *every* observation of the public tree,
including checks of metadata, acceptance, and singleton content. -/
def replaceEdges (es : List (List Edge)) (x : String) : Option Result :=
  if x = A then (LinkRepair.get x).map (fun r => (r.1,es)) else LinkRepair.get x

theorem invisible (es : List (List Edge)) (x : String) :
    (replaceEdges es x).map Prod.fst = (LinkRepair.get x).map Prod.fst := by
  unfold replaceEdges
  split <;> cases LinkRepair.get x <;> rfl

theorem detects (es : List (List Edge))
    (bad : es ≠ [[([.item 2],some [.item 0])]]) : ¬ Spec (replaceEdges es) := by
  intro accepted
  have obs := necessary.2.2.2.2.1
  cases h : LinkRepair.get A with
  | none => simp [h] at obs
  | some r =>
    have hm : replaceEdges es A = some (r.1,es) := by simp [replaceEdges,h]
    have eq := (unique accepted original hm h).2
    simp [h] at obs
    exact bad (eq.trans obs)

theorem rejects_both :
    ¬ Spec (replaceEdges [[([.item 2],some [.item 1])]]) ∧
    ¬ Spec (replaceEdges [[([.item 1],some [.item 0])]]) :=
  ⟨detects _ (by decide),detects _ (by decide)⟩

/-- The public tree plus all validation events still cannot determine
the graph. This is a lower bound even when the examples are acyclic. -/
def summary (x : String) := ((LinkRepair.get x).map Prod.fst,events x)

theorem no_decoder :
    ¬ ∃ read : (Option Docs × Option (List L4YAML.Proofs.Serialization.SerializationWellFormed.Event)) → Option (List (List Edge)),
        ∀ x, read (summary x) = (LinkRepair.get x).map Prod.snd := by
  rintro ⟨read,ok⟩
  obtain ⟨hab,_,ev,_,ea,eb,_⟩ := necessary
  have eq : summary A = summary B := by unfold summary; rw [hab,ev]
  have bad := (ok A).symm.trans ((congrArg read eq).trans (ok B))
  rw [ea,eb] at bad
  simp at bad

#print axioms no_decoder
#print axioms original
#print axioms unique
#print axioms invisible
#print axioms detects
#print axioms rejects_both
end GraphContract
