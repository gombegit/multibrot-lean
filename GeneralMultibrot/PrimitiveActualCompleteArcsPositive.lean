/-
SPDX-License-Identifier: Apache-2.0
Actual canonical representatives for the retained-width source Arcs.
Additive orientedclass-inequivalence strengthening of the same explicit
construction from PrimitiveActualCompleteArcsMass; original unchanged.
No horizontal wide class is lost in the physical marking or relabeling.
The collar width comparison is the only separate scale input here.
-/
module
public import GeneralMultibrot.PrimitiveActualHorizontalMass
public import GeneralMultibrot.PrimitiveActualCompleteDiagram

@[expose] public section
open Set Filter Function
open scoped Classical BigOperators
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveActualArcBookkeeping
namespace GeneralMultibrot.PrimitiveActualCompleteArcsPositive
noncomputable section
set_option maxHeartbeats 3000000

/-- The complete physical measured diagram gives the exact source
arc carrier, with each orientation represented by a genuine canonical
arc, actual markings, retained weights, and completeness for all
wide horizontal physical classes. -/
theorem actual_complete_arcs_with_positive_and_distinctness {p m : ℕ} [NeZero p]
    {Y : Set ℂ} {N : Option (Fin p)→Filter ℂ}
    {P : Option (Fin p)→ℂ→ℂ} {h : Option (Fin p)→ℝ}
    (H : Sys Y N P h) (a : Fin m→Arc P h) (D : MeasuredCanonicalFamily H a)
    {κ w : ℝ} (hw : 0<w) (hκ : 1≤κ) (hκ' : κ≤1.05)
    (hscale : ∀ i,1/h (some i)≤κ*w)
    (hcard : Fintype.card {i : Fin m // 0<D.X i}+3≤3*p)
    (hneq:∀i j,i≠j→¬(a i).Rel H.pos (a j))
    (hcomplete : ∀ b : Arc P h,2<b.wid→∃ i,b.Rel H.pos (a i)∧0<D.X i)
    (hinc : ∀ e,∑ k,incid a k e*D.X k≤1/h e)
    (herr : ∑ e,(1/h e-∑ k,incid a k e*D.X k)≤53*p) :
    ∃ (A : Arcs p κ w (1/h none) 53)
      (b : A.Arc→Arc P h) (idx : A.Arc→Fin m) (forward : A.Arc→Bool),
      (∀ α,b α=if forward α then a (idx α) else (a (idx α)).rev H.pos) ∧
      (∀ α,idx (A.rev α)=idx α ∧ forward (A.rev α)= !(forward α)) ∧
      (∀ α,A.X α=D.X (idx α) ∧ A.X α=(b α).wid-2) ∧
      (∀ α,0<D.X (idx α) ∧ 0<A.X α) ∧
      (∀ α,(b α).e=some ((ZMod.finEquiv p).symm (A.asrc α))) ∧
      (∀ α,(b α).f=some ((ZMod.finEquiv p).symm (A.atgt α))) ∧
      (∀ i,A.lw i=1/h (some ((ZMod.finEquiv p).symm i))) ∧
      (∀ c : Arc P h,c.e≠none→c.f≠none→2<c.wid→∃ α,c.Eqv (b α) ∧ A.X α=c.wid-2) ∧
      (∀ α β,α≠β→¬(b α).Eqv (b β))∧
      A.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j := by
  classical
  let E : Option (Fin p) ≃ Option (ZMod p) := Equiv.optionCongr (ZMod.finEquiv p).toEquiv
  let e : Fin m→Option (ZMod p) := fun k=>E (a k).e
  let f : Fin m→Option (ZMod p) := fun k=>E (a k).f
  let L : Option (ZMod p)→ℝ := fun i=>1/h (E.symm i)
  have hE (x : Option (Fin p)) : E x=none ↔ x=none := by
    constructor
    · intro hx; exact E.injective (by simpa [E] using hx)
    · rintro rfl; rfl
  have hsc (i : ZMod p) : L (some i)≤κ*w := hscale ((ZMod.finEquiv p).symm i)
  have hX : ∀ k,0≤D.X k := fun k=>by rw [D.width_eq];exact le_max_left _ _
  have hca : Fintype.card (Horizontal e f D.X)≤3*p := by
    let F : Horizontal e f D.X→{i : Fin m // 0<D.X i} := fun k=>⟨k.val,k.2.2⟩
    exact (Fintype.card_le_of_injective F (by intro i j hh;exact Subtype.ext (congrArg (fun x : {i : Fin m // 0<D.X i}=>x.val) hh))).trans (by omega)
  have hI (k : Fin m) (x : Option (Fin p)) :
      incidence e f k (E x)=incid a k x := by
    simp [incidence,incid,e,f,E.injective.eq_iff] <;> split_ifs <;> rfl
  have hIn (x : Option (ZMod p)) : ∑ k,incidence e f k x*D.X k≤L x := by
    rw [←E.apply_symm_apply x]
    simp_rw [hI]
    simpa [L] using hinc (E.symm x)
  have hEr : ∑ i,(L i-∑ k,incidence e f k i*D.X k)≤53*p := by
    rw [←E.sum_comp (fun i=>L i-∑ k,incidence e f k i*D.X k)]
    simp_rw [hI]
    simpa [L] using herr
  let A := toArcs e f D.X L hw hκ hκ' hsc hX hca hIn hEr
  let B : A.Arc→Arc P h := fun α=>if α.2 then a α.1.val else (a α.1.val).rev H.pos
  let I : A.Arc→Fin m := fun α=>α.1.val
  let O : A.Arc→Bool := fun α=>α.2
  have hRevWidth (k : Fin m) : ((a k).rev H.pos).wid=(a k).wid := by
    exact Arc.Rel.wid H GeneralMultibrot.CanonicalQuadIntegral.quadMap
      (Or.inr (Arc.Eqv.refl _))
  have hWeight (α : A.Arc) : A.X α=(B α).wid-2 := by
    have hpos : 0<D.X α.1.val := α.1.2.2
    have heq := D.width_eq α.1.val
    rw [←(D.R α.1.val).wid] at heq
    have hp : 0<(a α.1.val).wid-2 := by
      by_contra! hh
      rw [max_eq_left hh] at heq
      linarith
    change D.X α.1.val=(B α).wid-2
    rw [heq,max_eq_right hp.le]
    cases hb : α.2 <;> simp [B,hb,hRevWidth]
  have hEnd {x : Option (Fin p)} (hx : E x≠none) :
      x=some ((ZMod.finEquiv p).symm ((E x).getD 0)) := by
    cases x with
    | none=>exfalso;exact hx rfl
    | some j=>simp [E]
  have hSrc (α : A.Arc) : (B α).e=some ((ZMod.finEquiv p).symm (A.asrc α)) := by
    have hx := α.1.2.1.1
    have hy := α.1.2.1.2
    cases hb : α.2
    · change (if α.2 then a α.1.val else (a α.1.val).rev H.pos).e=
        some ((ZMod.finEquiv p).symm ((if α.2 then e α.1.val else f α.1.val).getD 0))
      simp only [hb,Bool.false_eq_true,if_false,Arc.rev]
      exact hEnd hy
    · change (if α.2 then a α.1.val else (a α.1.val).rev H.pos).e=
        some ((ZMod.finEquiv p).symm ((if α.2 then e α.1.val else f α.1.val).getD 0))
      simp only [hb,if_true]
      exact hEnd hx
  have hPend (α : A.Arc) : B (A.rev α)=(B α).rev H.pos := by
    rcases α with ⟨k,_|_⟩ <;> rfl
  refine ⟨A,B,I,O,(fun _=>rfl),(fun _=>⟨rfl,rfl⟩),(fun α=>⟨rfl,hWeight α⟩),(fun α=>⟨α.1.2.2,α.1.2.2⟩),hSrc,?_,(fun _=>rfl),?_,?_,?_⟩
  · intro α
    have hh := hSrc (A.rev α)
    rw [hPend,A.asrc_rev] at hh
    exact hh
  · intro c hce hcf hcw
    obtain ⟨k,hrel,hpos⟩ := hcomplete c hcw
    have hinner : e k≠none ∧ f k≠none := by
      rcases hrel with hh|hh
      · exact ⟨fun he=>hce (hh.1.trans (hE _ |>.1 he)),fun hf=>hcf (hh.2.1.trans (hE _ |>.1 hf))⟩
      · exact ⟨fun he=>hcf (hh.2.1.trans (hE _ |>.1 he)),fun hf=>hce (hh.1.trans (hE _ |>.1 hf))⟩
    let k' : Horizontal e f D.X := ⟨k,hinner,hpos⟩
    have hEq (α : A.Arc) (hh : c.Eqv (B α)) : A.X α=c.wid-2 := by
      rw [hWeight α,Arc.Rel.wid H GeneralMultibrot.CanonicalQuadIntegral.quadMap (Or.inl hh)]
    rcases hrel with hh|hh
    · exact ⟨(k',true),hh,hEq (k',true) hh⟩
    · exact ⟨(k',false),hh,hEq (k',false) hh⟩
  · intro α β hne
    have hh:(I α,O α)≠(I β,O β):=by
      intro he
      have h1:α.1=β.1:=Subtype.ext (congrArg (fun z:Fin m×Bool=>z.1) he)
      have h2:α.2=β.2:=congrArg (fun z:Fin m×Bool=>z.2) he
      exact hne (Prod.ext h1 h2)
    exact ori_neq H hneq (I α,O α) (I β,O β) hh
  · change (∑α:Oriented e f D.X,weight e f D.X α)/2=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j
    simpa only [e,f,hE] using GeneralMultibrot.PrimitiveActualHorizontalMass.exact_horizontal_weight_sum e f D.X hX

end
end GeneralMultibrot.PrimitiveActualCompleteArcsPositive

#print axioms GeneralMultibrot.PrimitiveActualCompleteArcsPositive.actual_complete_arcs_with_positive_and_distinctness
