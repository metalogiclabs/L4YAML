import GrammarLayoutStreamRun
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarLayoutRole L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Need)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep colon_adjacency)
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal

open L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.LayoutFlowGuard

lemma adjacency_sep {p : ScannerState} {c : Char} (h : c=',' ∨ c=']' ∨ c='}') :
    scanNextToken_checkFlowAdjacency p c=.ok () := by
  exact checkFlowAdjacency_ok_of_sepChar (by rcases h with rfl|rfl|rfl <;> simp)

lemma plain_not_comma {n : Nat} {ctx : YamlContext} {q r : SurfPos} (h : SNsPlain n ctx q r) :
    q.chars.head?≠some ',' := by
  obtain ⟨c,cs,hq,hf⟩ := plain_facts h
  rw [hq]; intro he; simp at he; subst c; exact hf.noFlow.2.2.2.2 rfl

theorem layout_flow_guards {i : String} {s p : ScannerState} {f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    scanNextToken_checkFlowAdjacency p c=.ok () ∧
      (c=',' → FlowEntryOk p.tokens) := by
  obtain ⟨src⟩ := selected path hf h hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hbyte,hrole,hreal,hfrag,hrest⟩ := src
  have hpr := (role_prepare_preserves hf hreal hp).trans hrole
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hne := native_nonempty path hf
  have hcan : Can true .starter u → scanNextToken_checkFlowAdjacency p c=.ok () :=
    fun hu => role_adjacency_start (by rwa [hpf,hpr])
  generalize hstk : s.flowStack.toList.reverse=stack at hfrag hne
  cases hfrag with
  | seqOpen hl hn =>
    have hch : q.chars.head?=some '[' := by cases hl; rfl
    have he := Option.some.inj (hbyte.symm.trans hch)
    subst c
    have hm : (!stack.isEmpty)=true := by cases stack <;> simp_all
    exact ⟨hcan (by simpa [hm] using hn),by intro he; cases he⟩
  | mapOpen hl hn =>
    have hch : q.chars.head?=some '{' := by cases hl; rfl
    have he := Option.some.inj (hbyte.symm.trans hch)
    subst c
    have hm : (!stack.isEmpty)=true := by cases stack <;> simp_all
    exact ⟨hcan (by simpa [hm] using hn),by intro he; cases he⟩
  | seqClose hl _ =>
    have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ']' from by cases hl; rfl))
    subst c; exact ⟨adjacency_sep (.inr (.inl rfl)),by intro he; cases he⟩
  | mapClose hl _ =>
    have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '}' from by cases hl; rfl))
    subst c; exact ⟨adjacency_sep (.inr (.inr rfl)),by intro he; cases he⟩
  | neutral hr hn hs =>
    have hm : (!k.isEmpty)=true := by cases k with | nil => exact (hne rfl).elim | cons => rfl
    cases hr with
    | sep _ => exact (hs rfl).elim
    | plain hl _ _ =>
      exact ⟨hcan (by simpa [Need,hm] using hn),fun he => (plain_not_comma hl (he ▸ hbyte)).elim⟩
    | quotedSingle hl _ _ =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '\'' from by cases hl; cases ‹GLit '\'' q _›; rfl))
      subst c; exact ⟨hcan (by simpa [Need,hm] using hn),by intro he; cases he⟩
    | quotedDouble hl _ =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '"' from by cases hl; cases ‹GLit '"' q _›; rfl))
      subst c; exact ⟨hcan (by simpa [Need,hm] using hn),by intro he; cases he⟩
    | tag hl _ =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '!' from by obtain ⟨_,_,rfl⟩ := tag_head hl; rfl))
      subst c; exact ⟨hcan (by simpa [Need,hm] using hn),by intro he; cases he⟩
    | anchor hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '&' from by obtain ⟨_,_,rfl⟩ := anchor_head hl; rfl))
      subst c; exact ⟨hcan (by simpa [Need,hm] using hn),by intro he; cases he⟩
    | alias hl _ =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '*' from by obtain ⟨_,_,rfl⟩ := alias_head hl; rfl))
      subst c; exact ⟨hcan (by simpa [Need,hm] using hn),by intro he; cases he⟩
    | question hl _ =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some '?' from by cases hl; rfl))
      subst c
      have hu : u=.fresh := hn.resolve_left (by rw [hm]; decide)
      exact ⟨hcan (.inr (.inl hu)),by intro he; cases he⟩
    | colon hl hfol =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hsel := ordinary_colon_candidate hcorr hl hpf (hfol.resolve_left (by rw [hm]; decide)).1
      exact ⟨colon_adjacency hsel,by intro he; cases he⟩
    | gluedColon hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hsel := prefix_glued path hf hreal (hrole.trans hn.2) hp
      rw [adOf_flow_prep path hf hp] at hsel
      exact ⟨colon_adjacency hsel,by intro he; cases he⟩
    | comma hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ',' from by cases hl; rfl))
      subst c
      exact ⟨adjacency_sep (.inl rfl),fun _ => role_comma_ok (by rw [hpr]; exact hn.2)⟩

theorem member_flow_guards {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    scanNextToken_checkFlowAdjacency p c=.ok () ∧ (c=',' → FlowEntryOk p.tokens) := by
  obtain ⟨_,h⟩ := native_layout hm path hf
  exact layout_flow_guards path hf h hp

#print axioms member_flow_guards
end L4YAML.Tests.Guards.LayoutFlowGuard
