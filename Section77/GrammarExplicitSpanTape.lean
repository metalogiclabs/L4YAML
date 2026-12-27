import GrammarBoundedKey
import GrammarTrackedSpanTape
import GrammarRoleIndicators
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Proofs.Acceptance (TrailingOk)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (PhaseAction Fragment Effect Rel Domain comp comp_domain_left comp_domain_right comp_rel)
namespace L4YAML.Tests.Guards.GrammarExplicitSpanTape

open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin KeyHead QuietAt)

/-- Explicit entry start is the real separated `?`, never a plain `?x`. -/
def QuestionHead (s : SurfPos) : Prop :=
  s.chars.head? = some '?' ∧ s.chars[1]?.all isBlankBool = true

inductive Tape : SurfPos → SurfPos → List Bool → List Bool → Role → Role →
    List Bool → List Bool → List Origin → List Origin → Nat → Bool → Prop where
  | nil {s stack r ps floor lock} (hf : floor ≤ stack.length := by simp) : Tape s s stack stack r r ps ps [] [] floor lock
  | atom {s m a b r u ps qs floor lock} : Fragment s m a b r u ps qs →
      (ha : floor ≤ a.length := by simp) → (hb : floor ≤ b.length := by simp) →
      (hq : lock = true → QuietAt floor a b r u ps qs := by simp [QuietAt]) → Tape s m a b r u ps qs [] [] floor lock
  | append {s m f a b c r u v ps qs rs live explicit floor lock} :
      Tape s m a b r u ps qs live explicit floor lock → Tape m f b c u v qs rs [] [] floor lock → Tape s f a c r v ps rs live explicit floor lock
  | pending {origin k f : SurfPos} {owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {floor : Nat} {lock : Bool} :
      u = .fresh → owner ≠ [] → KeyHead origin → skipSep origin = origin → k.chars <:+ origin.chars → BoundedKeyLine origin k → GLit ':' k f →
      Tape origin k owner owner u v ps qs [] [] owner.length true →
      Tape k f owner owner v w qs rs [] [] owner.length false →
      (hf : floor ≤ owner.length := by simp) → (hq : lock = true → floor < owner.length := by simp) →
      Tape origin f owner owner u w ps rs [] [] floor lock
  | started {origin s k f : SurfPos} {stack owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {live explicit : List Origin} {floor : Nat} {lock : Bool} :
      owner ≠ [] → skipSep origin = origin → k.chars <:+ origin.chars → BoundedKeyLine origin k → GLit ':' k f →
      Tape s k stack owner u v ps qs live explicit owner.length true →
      Tape k f owner owner v w qs rs [] [] owner.length false →
      (hf : floor ≤ owner.length := by simp) → (hq : lock = true → floor < owner.length := by simp) →
      Tape s f stack owner u w ps rs (⟨owner.length,origin,k⟩::live) explicit floor lock

  | explicitPending {origin k f : SurfPos} {owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {floor : Nat} {lock : Bool} :
      u=.fresh → owner≠[] → QuestionHead origin → skipSep origin=origin → GLit ':' k f →
      Tape origin k owner owner u v ps qs [] [] owner.length true →
      Tape k f owner owner v w qs rs [] [] owner.length false →
      (hf : floor ≤ owner.length := by simp) → (hq : lock=true → floor < owner.length := by simp) →
      Tape origin f owner owner u w ps rs [] [] floor lock
  | explicitStarted {origin s k f : SurfPos} {stack owner : List Bool} {u v w : Role}
      {ps qs rs : List Bool} {live explicit : List Origin} {floor : Nat} {lock : Bool} :
      owner≠[] → QuestionHead origin → skipSep origin=origin → GLit ':' k f →
      Tape s k stack owner u v ps qs live explicit owner.length true →
      Tape k f owner owner v w qs rs [] [] owner.length false →
      (hf : floor ≤ owner.length := by simp) → (hq : lock=true → floor < owner.length := by simp) →
      Tape s f stack owner u w ps rs live (⟨owner.length,origin,k⟩::explicit) floor lock

lemma Tape.lower {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {ls ex : List Origin} {floor low : Nat} {lock lock' : Bool}
    (h : Tape s f a b u v ps qs ls ex floor lock) (hf : low ≤ floor)
    (hq : lock' = true → lock = true ∨ low < floor) : Tape s f a b u v ps qs ls ex low lock' := by
  induction h with
  | nil h => exact .nil (Nat.le_trans hf h)
  | atom h ha hb hq0 =>
    refine .atom h (Nat.le_trans hf ha) (Nat.le_trans hf hb) ?_
    intro hl heq hab
    rcases hq hl with hlock | hlt
    · exact hq0 hlock (by omega) hab
    · omega
  | append _ _ ih1 ih2 => exact .append (ih1 hf hq) (ih2 hf hq)
  | pending hrole hne hkey h1 h2 h3 h4 hl hr hfloor hquiet _ _ =>
    refine .pending hrole hne hkey h1 h2 h3 h4 hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega
  | started hne h1 h2 h3 h4 hl hr hfloor hquiet _ _ =>
    refine .started hne h1 h2 h3 h4 hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega

  | explicitPending hrole hne hkey hhead hcol hl hr hfloor hquiet _ _ =>
    refine .explicitPending hrole hne hkey hhead hcol hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega
  | explicitStarted hne hkey hhead hcol hl hr hfloor hquiet _ _ =>
    refine .explicitStarted hne hkey hhead hcol hl hr (Nat.le_trans hf hfloor) ?_
    intro he; rcases hq he with ht | ht
    · exact Nat.lt_of_le_of_lt hf (hquiet ht)
    · omega

lemma Tape.bounds {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {ls ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs ls ex floor lock) : floor ≤ a.length ∧ floor ≤ b.length := by
  induction h with
  | nil h => exact ⟨h,h⟩
  | atom _ ha hb _ => exact ⟨ha,hb⟩
  | append _ _ ih1 ih2 => exact ⟨ih1.1,ih2.2⟩
  | pending _ _ _ _ _ _ _ _ _ hf _ _ _ => exact ⟨hf,hf⟩
  | started _ _ _ _ _ _ _ hf _ ih _ => exact ⟨Nat.le_trans hf ih.1,hf⟩

  | explicitPending _ _ _ _ _ _ _ hf _ _ _ => exact ⟨hf,hf⟩
  | explicitStarted _ _ _ _ _ _ hf _ ih _ => exact ⟨Nat.le_trans hf ih.1,hf⟩

/-- Erase only the explicit annotation; the already-qualified implicit
origin tape is recovered without modifying its grammar or native meaning. -/
lemma Tape.erase {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {ls ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs ls ex floor lock) :
    L4YAML.Tests.Guards.GrammarTrackedSpanTape.Tape s f a b u v ps qs ls floor lock := by
  induction h with
  | nil h => exact .nil h
  | atom h ha hb hq => exact .atom h ha hb hq
  | append _ _ ih1 ih2 => exact .append ih1 ih2
  | pending hrole hne hkey hhead hspan hline hcol _ _ hf hq ih1 ih2 =>
    exact .pending hrole hne hkey hhead hspan hline hcol ih1 ih2 hf hq
  | started hne hhead hspan hline hcol _ _ hf hq ih1 ih2 =>
    exact .started hne hhead hspan hline hcol ih1 ih2 hf hq
  | explicitPending _ _ _ _ _ _ _ hf hq ih1 ih2 =>
    exact .append (ih1.lower hf (fun _ => .inl rfl)) (ih2.lower hf (fun h => .inr (hq h)))
  | explicitStarted _ _ _ _ _ _ hf hq ih1 ih2 =>
    exact .append (ih1.lower hf (fun _ => .inl rfl)) (ih2.lower hf (fun h => .inr (hq h)))

/-- Every live explicit note owns a positive depth and its actual `?` and
`:` positions, with no one-line assumption. -/
lemma Tape.explicit_bounds {s f : SurfPos} {a b ps qs : List Bool} {u v : Role} {ls ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs ls ex floor lock) : ∀ n ∈ ex,
      floor ≤ n.depth ∧ 0 < n.depth ∧ n.depth ≤ a.length ∧ QuestionHead n.start ∧ n.colon.chars.head?=some ':' := by
  induction h with
  | nil _ | atom _ _ _ _ | pending _ _ _ _ _ _ _ _ _ _ _ _ | explicitPending _ _ _ _ _ _ _ _ _ _ _ => simp
  | append _ _ ih1 _ => exact ih1
  | started _ _ _ _ _ _ _ hf _ ih1 _ =>
    intro n hn
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih1 n hn
    exact ⟨Nat.le_trans hf h1,h2,h3,h4,h5⟩
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hquiet ih1 ih2 =>
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · refine ⟨hfloor,?_,hl.bounds.1,hkey,?_⟩
      · cases b <;> simp_all
      · cases hcol; rfl
    · obtain ⟨h1,h2,h3,h4,h5⟩ := ih1 n hn
      exact ⟨Nat.le_trans hfloor h1,h2,h3,h4,h5⟩

abbrev Balanced (mode : Bool) (e : Effect) (pre post : Demand) (s m : SurfPos) :=
  ∀ stack, (!stack.isEmpty) = mode → ∀ before, Can mode pre before →
    ∀ p ps, Domain e p →
    ∃ after q, Tape s m stack stack before after (p::ps) (q::ps) [] [] stack.length (e == .quiet) ∧ Can mode post after ∧ Rel e p q

lemma weaken {mode : Bool} {e : Effect} {P Q R S : Demand} {s m : SurfPos}
    (h : Balanced mode e P Q s m)
    (hp : ∀ r, Can mode R r → Can mode P r := by intro r hr; cases r <;> simp_all [Can])
    (hq : ∀ r, Can mode Q r → Can mode S r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced mode e R S s m := by
  intro stack hm r hr p ps hd
  obtain ⟨t,q,ht,hqt,hrel⟩ := h stack hm r (hp _ hr) p ps hd
  exact ⟨t,q,ht,hq _ hqt,hrel⟩

lemma seq {mode : Bool} {e₁ e₂ : Effect} {P Q R : Demand} {s m f : SurfPos}
    (h : Balanced mode e₁ P Q s m) (h' : Balanced mode e₂ Q R m f) :
    Balanced mode (comp e₁ e₂) P R s f := by
  intro stack hm r hr p ps hd
  obtain ⟨u,q,hu,hqu,hrel⟩ := h stack hm r hr p ps (comp_domain_left _ _ _ hd)
  obtain ⟨v,t,hv,hsv,hrel'⟩ := h' stack hm u hqu q ps (comp_domain_right _ _ _ _ hd hrel)
  have hq : (comp e₁ e₂ == .quiet) = true → (e₁ == .quiet) = true ∧ (e₂ == .quiet) = true := by
    cases e₁ <;> cases e₂ <;> decide
  exact ⟨v,t,.append (hu.lower (Nat.le_refl _) (fun h => .inl (hq h).1)) (hv.lower (Nat.le_refl _) (fun h => .inl (hq h).2)),hsv,comp_rel _ _ _ _ _ hd hrel hrel'⟩

/-- Composition of the original key grammar and the colon grammar records
the exact original key-start witness; no scanner result is used. -/
lemma seqKeySpan {P : Demand} {s k m : SurfPos}
    (h : Balanced true .quiet .fresh P s k)
    (hkey : KeyHead s) (hhead : skipSep s = s) (hspan : k.chars <:+ s.chars) (hl : BoundedKeyLine s k) (hcol : GLit ':' k m)
    (h' : Balanced true .colon P .mid k m) : Balanced true .colon .fresh .mid s m := by
  intro stack hm before hb p ps hp
  obtain ⟨u,q,ht,hu,hq⟩ := h stack hm before hb p ps trivial
  have hq' : q = p := hq
  subst q
  obtain ⟨v,r,ht',hv,hr⟩ := h' stack hm u hu p ps hp
  have hb' : before = .fresh := by simpa [Can] using hb
  have hn : stack ≠ [] := by intro hz; simp [hz] at hm
  exact ⟨v,r,.pending hb' hn hkey hhead hspan hl hcol ht ht',hv,hr⟩

/-- The explicit sequence key begins with the original `?` and may span
lines. The question sets no value phase, and the key body is quiet at its
owner until its own colon; nested collections are still unconstrained. -/
lemma seqExplicitSpan {P : Demand} {s a k m : SurfPos}
    (hquestion : GLit '?' s a) (hblank : blankHead a.chars=true)
    (hbody : Balanced true .quiet .mid P a k) (hcol : GLit ':' k m)
    (h' : Balanced true .colon P .mid k m) : Balanced true .colon .fresh .mid s m := by
  intro stack hm before hb p ps hp
  have he : p=false := hp
  subst p
  have hb' : before=.fresh := by simpa [Can] using hb
  subst before
  have hne : stack≠[] := by intro hz; simp [hz] at hm
  obtain ⟨u,q,ht,hu,hq⟩ := hbody stack hm .mid rfl false ps trivial
  have hq' : q=false := hq
  subst q
  obtain ⟨v,r,ht',hv,hr⟩ := h' stack hm u hu false ps rfl
  have hhead : QuestionHead s := by
    cases hquestion
    refine ⟨rfl,?_⟩
    simpa [List.getElem?_cons_succ, List.head?_eq_getElem?] using L4YAML.Tests.Guards.GrammarRoleIndicators.blankHead_native hblank
  have hskip : skipSep s=s := by cases hquestion; simp [skipSep,skip]
  have hqread : Read (!stack.isEmpty) s a .question := .question hquestion (.inr hblank)
  have htq : Tape s a stack stack .fresh .mid (false::ps) (false::ps) [] [] stack.length true := by
    exact .atom (.neutral hqread (.inr rfl) (by simp [PhaseAction,hm]))
  exact ⟨v,r,.explicitPending rfl hne hhead hskip hcol (.append htq ht) ht',hv,hr⟩

lemma entryify {mode : Bool} {e : Effect} {P Q : Demand} {s m : SurfPos}
    (h : Balanced mode e P Q s m) (he : Domain e false := by simp [Domain,comp]) :
    Balanced mode .entry P Q s m := by
  intro stack hm r hr p ps hd
  have hp : p = false := hd
  subst p
  obtain ⟨v,q,hv,hsv,_⟩ := h stack hm r hr false ps he
  exact ⟨v,q,hv.lower (Nat.le_refl _) (by intro h; contradiction),hsv,rfl⟩

lemma oneSep {mode : Bool} {P : Demand} {s m : SurfPos} (h : Read mode s m .trivia) :
    Balanced mode .quiet P P s m := by
  intro stack hm r hr p ps _
  exact ⟨r,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.trivia) (hm.symm ▸ h) trivial rfl),hr,rfl⟩
lemma oneOutside {s m : SurfPos} (h : Read false s m .outside) :
    Balanced false .quiet .any .mid s m := by
  intro stack hm r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.outside) (hm.symm ▸ h) hm rfl),rfl,rfl⟩
lemma onePlain {mode : Bool} {s m : SurfPos} (h : Read mode s m .plain) :
    Balanced mode .quiet .starter .node s m := by
  intro stack hm r hr p ps _
  refine ⟨.yaml,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.plain) (hm.symm ▸ h) ?_ rfl),by simp [Can],rfl⟩
  simpa [Need,hm] using hr
lemma oneJson {mode : Bool} {s m : SurfPos} (h : Read mode s m .json) :
    Balanced mode .quiet .starter .json s m := by
  intro stack hm r hr p ps _
  refine ⟨.json,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.json) (hm.symm ▸ h) ?_ rfl),rfl,rfl⟩
  simpa [Need,hm] using hr
lemma oneProp {mode : Bool} {s m : SurfPos} (h : Read mode s m .prop) :
    Balanced mode .quiet .starter .mid s m := by
  intro stack hm r hr p ps _
  refine ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.prop) (hm.symm ▸ h) ?_ rfl),rfl,rfl⟩
  simpa [Need,hm] using hr
lemma oneQuestion {mode : Bool} {s m : SurfPos} (h : Read mode s m .question) :
    Balanced mode (if mode then .fresh else .quiet) .fresh .mid s m := by
  cases mode
  · intro stack hm r hr p ps _
    exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h)
      (Or.inr hr) (by simp [PhaseAction,hm])),rfl,rfl⟩
  · intro stack hm r hr p ps hd
    exact ⟨.mid,false,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h)
      (Or.inr hr) (by simp [PhaseAction,hm]; exact hd)),rfl,⟨hd,rfl⟩⟩
lemma oneQuestionBlock {s m : SurfPos} (h : Read false s m .question) :
    Balanced false .quiet .any .mid s m := by
  intro stack hm r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h) (Or.inl hm) (by simp [PhaseAction,hm])),rfl,rfl⟩
lemma oneColon {mode : Bool} {s m : SurfPos} (h : Read mode s m .colon) :
    Balanced mode (if mode then .colon else .quiet) .any .mid s m := by
  cases mode
  · intro stack hm r _ p ps _
    exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h) trivial
      (by simp [PhaseAction,hm])),rfl,rfl⟩
  · intro stack hm r _ p ps hd
    exact ⟨.mid,true,.atom (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h) trivial
      (by simp [PhaseAction,hm]; exact hd)),rfl,⟨hd,rfl⟩⟩
lemma oneGluedColon {s m : SurfPos} (h : Read true s m .gluedColon) :
    Balanced true .colon .json .mid s m := by
  intro stack hm r hr p ps hd
  exact ⟨.mid,true,.atom (.neutral (stack:=stack) (before:=r) (act:=.gluedColon) (hm.symm ▸ h) ⟨hm,hr⟩
    (by simp [PhaseAction,hm]; exact hd)),rfl,⟨hd,rfl⟩⟩
lemma oneComma {s m : SurfPos} (h : Read true s m .comma) :
    Balanced true .reset .node .fresh s m := by
  intro stack hm r hr p ps _
  exact ⟨.fresh,false,.atom (.neutral (stack:=stack) (before:=r) (act:=.comma) (hm.symm ▸ h) ⟨hm,hr⟩ rfl),rfl,rfl⟩
lemma oneDash {s m : SurfPos} (h : Read false s m .dash) :
    Balanced false .quiet .any .mid s m := by
  intro stack hm r _ p ps _
  exact ⟨.mid,p,.atom (.neutral (stack:=stack) (before:=r) (act:=.dash) (hm.symm ▸ h) hm rfl),rfl,rfl⟩

lemma surroundSeq {mode : Bool} {e : Effect} {s a b f : SurfPos} (l : GLit '[' s a)
    (h : Balanced true e .fresh .any a b) (r : GLit ']' b f) (htrail : OuterEnd mode f)
    (he : Domain e false := by simp [Domain,comp]) :
    Balanced mode .quiet .starter .json s f := by
  intro stack hm before hbefore p ps _
  obtain ⟨after,q,ha,_,_⟩ := h (true::stack) rfl .fresh rfl false (p::ps) he
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,p,.append (.atom (.seqOpen l (hm.symm ▸ hbefore))) (.append (ha.lower (by simp) (fun _ => .inr (by simp))) (.atom (.seqClose r ht))),rfl,rfl⟩
lemma surroundMap {mode : Bool} {e : Effect} {s a b f : SurfPos} (l : GLit '{' s a)
    (h : Balanced true e .fresh .any a b) (r : GLit '}' b f) (htrail : OuterEnd mode f)
    (he : Domain e false := by simp [Domain,comp]) :
    Balanced mode .quiet .starter .json s f := by
  intro stack hm before hbefore p ps _
  obtain ⟨after,q,ha,_,_⟩ := h (false::stack) rfl .fresh rfl false (p::ps) he
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,p,.append (.atom (.mapOpen l (hm.symm ▸ hbefore))) (.append (ha.lower (by simp) (fun _ => .inr (by simp))) (.atom (.mapClose r ht))),rfl,rfl⟩

lemma optSep {mode : Bool} {P : Demand} {Q : SurfPos → SurfPos → Prop}
    (liftP : ∀ {s m}, Q s m → Balanced mode .quiet P P s m) {s m} (h : GOpt Q s m) :
    Balanced mode .quiet P P s m := by
  cases h with
  | none => exact fun _ _ r hr p _ _ => ⟨r,p,.nil,hr,rfl⟩
  | some _ h => exact liftP h

lemma flowcast {c : YamlContext} {P Q : Demand} {e : Effect} {s m : SurfPos}
    (h : L4YAML.Tests.Guards.GrammarContextTape.inside c = true)
    (p : Balanced (L4YAML.Tests.Guards.GrammarContextTape.inside c) e P Q s m) : Balanced true e P Q s m :=
  h ▸ p
lemma bcast {P Q : Demand} {s m : SurfPos} (h : Balanced false .quiet P Q s m)
    (hp : ∀ r, Can false .any r → Can false P r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced false .quiet .any .any s m := weaken h hp (fun _ _ => trivial)
lemma empty {mode : Bool} {P : Demand} {s : SurfPos} : Balanced mode .quiet P P s s :=
  fun _ _ r hr p _ _ => ⟨r,p,.nil,hr,rfl⟩
end L4YAML.Tests.Guards.GrammarExplicitSpanTape
