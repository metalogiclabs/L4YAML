import SkipLineSound
import Tests.Guards.Proofs.DirectiveWithoutDocument
import Tests.Guards.Proofs.OwedAliasBridges
import Tests.Guards.Proofs.OwedHere
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PrologReading
open L4YAML.Tests.Guards.DirectiveWithoutDocument
open L4YAML.Tests.Guards.SkipLineSound
namespace L4YAML.Tests.Guards.OwedDirectiveCursor

/-- A directive's actual trailing break, followed by its prolog reading,
constructs the complete cursor relation rather than only its head. -/
lemma cursor_directive_of_shape {i : String} {s : ScannerState} {sp : SurfPos}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (hc : ScannerSurfCorr s sp)
    (hd : s.directivesPresent = true)
    (hp : parkOf s = .directive) (hprops : propsOf s = [])
    (hl : levelsOf s = []) (hf : s.flowLevel = 0)
    (hbrk : sp.chars = [] ∨ ∃ ch rest, sp.chars = ch::rest ∧ isLineBreakBool ch = true) :
    Cursor i s := by
  obtain ⟨a,b,x,f,e₁,e₂,ev,h0,hrest,hm,hbody,hchain,hfend⟩ :=
    (reading_of_prefix m path (allow_of_present path hd) hc).2 hd
  have hnon : (skipSep sp).chars ≠ [] := by
    rcases pending_head m path hd hc with ⟨r,hr⟩ | ⟨r,hr,_⟩ <;> rw [hr] <;> simp
  have hcomments : SSLComments sp (skipSep sp) := by
    obtain ⟨cs,col⟩ := sp
    rcases hbrk with he | ⟨ch,rest,he,hb⟩
    · simp only at he; subst cs
      simp [skipSep,skip] at hnon
    · simp only at he; subst cs
      have hch : ch = '\n' ∨ ch = '\r' := by
        simpa [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] using hb
      have hskip : skipSep ⟨ch::rest,col⟩ = skip false rest 0 := by
        rcases hch with rfl | rfl <;> rfl
      rw [hskip] at h0 hnon ⊢
      have hB : SBComment ⟨ch::rest,col⟩ ⟨rest,0⟩ := by
        rcases hch with rfl | rfl
        · exact .break _ _ (.lf _ _)
        · exact .break _ _ (.cr _ _)
      exact .withComment _ _ _ (.noSep _ _ hB) (skip_lines rest h0 hnon)
  obtain ⟨er,hr⟩ := (L4YAML.Tests.Guards.OwedHere.chain_rest hchain).1 rfl
  have hh : OwedStatement.Head i s sp x (e₁++e₂) := by
    simp only [OwedStatement.Head,hf,↓reduceIte,BlockHead,hprops,List.isEmpty_nil,hp,
      reduceCtorEq,Node]
    exact TSeq.mk (P := Lift fun a b => GStar SLComment a b ∨ SSLComments a b)
      sp (skipSep sp) x [] (e₁++e₂) ⟨.inr hcomments,rfl⟩ (TSeq.mk (P := TStar TLDirective) (skipSep sp) a x e₁ e₂ hrest.star
      (TSeq.mk (P := Lift SCDirectivesEnd) (Q := TLExplicitBody) a b x [] e₂ ⟨hm,rfl⟩ hbody))
  exact L4YAML.Tests.Guards.OwedHere.cursor_of_head
    (L4YAML.Tests.Guards.OwedHere.input_of_prefix path) hc hl hh hr hfend

#print axioms cursor_directive_of_shape
end L4YAML.Tests.Guards.OwedDirectiveCursor
