/- Pure finite inequalities used only after actual measured
star families have been assigned. No width record geometry or
actual physical selection is inferred from this scalar lemma. -/
module
public import GeneralMultibrot.ActualALUniformEscapeBudget
@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace GeneralMultibrot.ActualALStarSelectionScalar
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem actual_choose_unspoiled_index {p n:ℕ}{K a lam:ℝ}
    (hp:0<p)(hn:n≤p)(hK:0<K)(ha:0<a)(hlam:0<lam)
    (W G:Fin n→ℝ)(hG:∀i,0≤G i∧G i≤W i)
    (hW:2*a*(p:ℝ)*K≤∑i,W i)
    (hLoss:∑i,(W i-G i)≤lam*a*(p:ℝ)*K/2):
    ∃i:Fin n,a*K≤W i∧W i-G i≤lam*W i:=by
  classical
  by_contra! hNo
  let J:Finset (Fin n):=Finset.univ.filter fun i=>a*K≤W i
  let L:Finset (Fin n):=Finset.univ.filter fun i=>¬a*K≤W i
  have hSplit:∑ i∈J,W i+∑ i∈L,W i=∑i,W i:=by
    unfold J L
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n=>a*K≤W i) (f:=W)
  have hSmall:∑i∈L,W i≤a*(p:ℝ)*K:=by
    calc
      _≤∑i∈L,a*K:=Finset.sum_le_sum fun i hi=>(le_of_not_ge (Finset.mem_filter.1 hi).2)
      _=(L.card:ℝ)*(a*K):=by rw[Finset.sum_const,nsmul_eq_mul]
      _≤(p:ℝ)*(a*K):=mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ L).trans (show Fintype.card (Fin n) ≤ p by simpa only [Fintype.card_fin] using hn)) (mul_nonneg ha.le hK.le)
      _=a*(p:ℝ)*K:=by ring
  have hLarge:a*(p:ℝ)*K≤∑i∈J,W i:=by linarith
  have hLo:lam*(a*(p:ℝ)*K)≤∑i∈J,(W i-G i):=by
    calc
      _≤lam*(∑i∈J,W i):=mul_le_mul_of_nonneg_left hLarge hlam.le
      _=∑i∈J,lam*W i:=by rw[Finset.mul_sum]
      _≤∑i∈J,(W i-G i):=Finset.sum_le_sum fun i hi=>(hNo i (Finset.mem_filter.1 hi).2).le
  have hSub:∑i∈J,(W i-G i)≤∑i:Fin n,(W i-G i):=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>sub_nonneg.mpr (hG i).2)
  have hP:0<lam*a*(p:ℝ)*K:=by positivity
  linarith [hLo.trans (hSub.trans hLoss)]

/-- A positive fraction of the weight carried by at most b²
actual star classes gives one genuinely wide class. -/
theorem actual_choose_wide_neighbour {m b:ℕ}{W:ℝ}(hW:0<W)
    (X:Fin m→ℝ)(J:Finset (Fin m))(hCard:J.card≤b*b)(hb:0<b)
    (hSum:W/2≤∑k∈J,X k):
    ∃k∈J,W/(2*(b:ℝ)^2)≤X k:=by
  have hbR:0<(b:ℝ):=by exact_mod_cast hb
  by_contra! h
  by_cases hE:J=∅
  · rw[hE,Finset.sum_empty] at hSum
    linarith
  have hne:J.Nonempty:=Finset.nonempty_iff_ne_empty.2 hE
  have hLt:∑k∈J,X k<∑k∈J,W/(2*(b:ℝ)^2):=
    Finset.sum_lt_sum_of_nonempty hne (fun k hk=>h k hk)
  have hCardR:(J.card:ℝ)≤(b:ℝ)^2:=by exact_mod_cast (by simpa only[pow_two] using hCard)
  rw[Finset.sum_const,nsmul_eq_mul] at hLt
  have hpos:0<W/(2*(b:ℝ)^2):=by positivity
  have hBound:(J.card:ℝ)*(W/(2*(b:ℝ)^2))≤W/2:=by
    calc
      _≤(b:ℝ)^2*(W/(2*(b:ℝ)^2)):=mul_le_mul_of_nonneg_right hCardR hpos.le
      _=W/2:=by field_simp <;> ring
  exact (not_lt_of_ge hSum) (hLt.trans_le hBound)

end GeneralMultibrot.ActualALStarSelectionScalar
