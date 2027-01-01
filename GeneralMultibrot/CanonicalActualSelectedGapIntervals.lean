/-
Private general-degree Multibrot AL5.3(a). On each genuine
peripheral end, take both actual orientations of the SAME retained
canonical classes. Their true ideal intervals are exactly disjoint
modulo the integer deck and the normalized length sum is exactly
the measured incidence ell-sum. No independent selection of
fictitious real intervals is needed.
-/
module
public import GeneralMultibrot.CanonicalActualIdealDeficit

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.CanonicalActualSelectedGapIntervals
set_option maxHeartbeats 2000000

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable {H:Sys Y N P h}{m:ℕ}

abbrev ChosenEnd (H:Sys Y N P h)(A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι):Type :=
  {u:Fin m×Bool // u.1∈K∧(ori H.pos A u).e=e}

theorem actual_chosen_end_count (A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι):
    Fintype.card (ChosenEnd H A K e)≤2*K.card:=by
  let f:ChosenEnd H A K e→K×Bool:=fun u=>(⟨u.val.1,u.prop.1⟩,u.val.2)
  have hf:Injective f:=by
    intro u v he;apply Subtype.ext
    exact Prod.ext (congrArg (fun q:K×Bool=>q.1.val) he) (congrArg (fun q:K×Bool=>q.2) he)
  simpa [mul_comm] using Fintype.card_le_of_injective f hf

theorem actual_chosen_end_ell_sum (A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι):
    (∑u:ChosenEnd H A K e,(ori H.pos A u.val).ell)=∑k∈K,incid A k e*(A k).ell:=by
  classical
  simp_rw [ori_ell H]
  let C:Finset (Fin m×Bool):=Finset.univ.filter fun u=>u.1∈K∧(ori H.pos A u).e=e
  have hC:∀u,u∈C↔u.1∈K∧(ori H.pos A u).e=e:=by simp [C]
  rw [←Finset.sum_subtype C hC (fun u:Fin m×Bool=>(A u.1).ell)]
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have hK:K=Finset.univ.filter fun k=>k∈K:=by simp
  conv_rhs => rw [hK,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Fintype.sum_bool]
  by_cases hk':k∈K
  · simp only [hk',true_and,if_true,ori,Bool.false_eq_true,ite_false,ite_true,Arc.rev,incid]
    split_ifs <;> ring
  · simp [hk']

/-- Genuine interval list: exactly all chosen marked orientations at
this physical end, disjoint with EVERY deck translate, with exact
total normalized ideal length and cardinality. -/
theorem actual_chosen_end_intervals (A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (hneq:∀i j,i≠j→¬(A i).Rel H.pos (A j)):
    ∃lo hi:ChosenEnd H A K e→ℝ,
      (∀u,lo u<hi u∧(ori H.pos A u.val).J=Ioo (lo u) (hi u))∧
      (∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n)))∧
      (∑u,(hi u-lo u))/h e=∑k∈K,incid A k e*(A k).ell:=by
  classical
  have key(u:ChosenEnd H A K e):∃lo hi,lo<hi∧(ori H.pos A u.val).J=Ioo lo hi:=
    H.Jv_Ioo (ori H.pos A u.val).L (ori H.pos A u.val).N
  choose lo hi hlt hJ using key
  refine ⟨lo,hi,fun u=>⟨hlt u,hJ u⟩,?_,?_⟩
  · intro i j n hDiff
    rw [disjoint_left]
    intro x hx hy
    have hx':x∈(ori H.pos A i.val).J:=by rw [hJ i];exact hx
    have hy':x-(n:ℝ)∈(ori H.pos A j.val).J:=by rw [hJ j];exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    by_cases hij:i=j
    · subst j
      have hn:=H.trans_disj (ori H.pos A i.val).L (ori H.pos A i.val).N (n:=n) hy' (by
        change x-(n:ℝ)+(n:ℝ)∈(ori H.pos A i.val).J
        simpa using hx')
      exact hDiff.elim (fun h=>h rfl) (fun h=>h hn)
    · have hSame:(ori H.pos A i.val).e=(ori H.pos A j.val).e:=i.prop.2.trans j.prop.2.symm
      have he:=Arc.eqv_of_meet H hSame (n:=-n) hx' (by simpa only [Int.cast_neg,sub_eq_add_neg] using hy')
      exact ori_neq H hneq i.val j.val (fun h=>hij (Subtype.ext h)) he
  · rw [Finset.sum_div]
    have hterm(u:ChosenEnd H A K e):(hi u-lo u)/h e=(ori H.pos A u.val).ell:=by
      rw [Arc.ell,hJ u,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (hlt u).le),u.prop.2]
    simp_rw [hterm]
    exact actual_chosen_end_ell_sum A K e

/-- The actual ideal deficit makes the explicit periodic residual
metric have area at most 65p (the ideal deficit 53p plus at most
12p for the interval collars). -/
theorem actual_selected_gap_metric_bound (A:Fin m→Arc P h)(K:Finset (Fin m))(e:ι)
    (hneq:∀i j,i≠j→¬(A i).Rel H.pos (A j))
    {p:ℕ}(hcard:K.card≤3*p)(hdef:1/h e-∑k∈K,incid A k e*(A k).ell≤53*p):
    ∃lo hi:ChosenEnd H A K e→ℝ,
      (∀u,lo u<hi u∧(ori H.pos A u.val).J=Ioo (lo u) (hi u))∧
      (∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n)))∧
      1/h e-(∑i,(hi i-lo i))/h e+2*Fintype.card (ChosenEnd H A K e)≤65*p:=by
  obtain ⟨lo,hi,hI,hD,hSum⟩:=actual_chosen_end_intervals A K e hneq
  refine ⟨lo,hi,hI,hD,?_⟩
  rw [hSum]
  have hCount: Fintype.card (ChosenEnd H A K e)≤6*p:=(actual_chosen_end_count A K e).trans (by omega)
  have hCount':(Fintype.card (ChosenEnd H A K e):ℝ)≤6*p:=by exact_mod_cast hCount
  linarith

end GeneralMultibrot.CanonicalActualSelectedGapIntervals
