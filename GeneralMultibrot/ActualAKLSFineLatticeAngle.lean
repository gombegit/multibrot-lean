/- Exact uniform lattice mesh rigidity. Order-preserving labels of
all degree-N roots of unity are fixed, and comparison with arbitrarily
fine such lattices determines every real angular distance. -/
module
public import GeneralMultibrot.ActualCoLandingPeriod
public import Mathlib.Order.Preorder.Finite

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualAKLSFineLatticeAngle
set_option maxHeartbeats 2500000

lemma actual_unit_root_angle_lattice {N:ℕ}(hN:0<N){x:ℝ}(hx:x∈Ico (0:ℝ) 1):
    (phaseAngle x)^N=1↔∃j:Fin N,x=(j:ℝ)/(N:ℝ):=by
  have hNR:0<(N:ℝ):=by exact_mod_cast hN
  constructor
  · intro he
    have hP:phaseAngle ((N:ℝ)*x)=phaseAngle 0:=by
      rw [phaseAngle_pow,he]
      simp [phaseAngle]
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hP
    rw [zero_add] at hk
    have hk₀:0≤k:=by
      exact_mod_cast (show (0:ℝ)≤(k:ℝ) from hk ▸ mul_nonneg hNR.le hx.1)
    have hkN:k<(N:ℤ):=by
      exact_mod_cast (show (k:ℝ)<(N:ℝ) from hk ▸ (by nlinarith [mul_pos hNR (sub_pos.2 hx.2)] : (N:ℝ)*x<(N:ℝ)))
    let j:Fin N:=⟨k.toNat,by omega⟩
    have hj:(j:ℝ)=(k:ℝ):=by
      change (k.toNat:ℝ)=(k:ℝ)
      exact_mod_cast (Int.toNat_of_nonneg hk₀)
    exact ⟨j,(eq_div_iff hNR.ne').2 (by rw [hj,mul_comm,hk])⟩
  · rintro ⟨j,rfl⟩
    rw [←phaseAngle_pow,show (N:ℝ)*((j:ℝ)/(N:ℝ))=j from by field_simp]
    simpa [phaseAngle] using (phaseAngle_add_int 0 (j:ℕ)).trans (by simp [phaseAngle])

/-- A strict ordered labeling of one complete actual uniform root
lattice cannot alter an index. -/
theorem actual_ordered_lattice_labels_eq {N:ℕ}(hN:0<N){f:Fin N→ℝ}
    (hf:StrictMono f)(hL:∀j:Fin N,∃k:Fin N,f j=(k:ℝ)/(N:ℝ)):
    ∀j:Fin N,f j=(j:ℝ)/(N:ℝ):=by
  choose g hg using hL
  have hNR:0<(N:ℝ):=by exact_mod_cast hN
  have hgStrict:StrictMono g:=by
    intro i j hij
    have he:=hf hij
    rw [hg i,hg j,div_lt_div_iff_of_pos_right hNR] at he
    exact_mod_cast he
  have hEq:g=id:=hgStrict.eq_id
  intro j
  simpa [hEq] using hg j

/-- Two real angles in the same ordered position relative to a
complete N-lattice differ by at most its mesh. -/
theorem actual_same_lattice_position_mesh {N:ℕ}(hN:0<N)
    {x y:ℝ}(hx:x∈Ico (0:ℝ) 1)(hy:y∈Ico (0:ℝ) 1)
    (hComp:∀j:Fin N,(x<(j:ℝ)/(N:ℝ)↔y<(j:ℝ)/(N:ℝ))):
    |x-y|≤1/(N:ℝ):=by
  have hNR:0<(N:ℝ):=by exact_mod_cast hN
  have hX:0≤(N:ℝ)*x:=mul_nonneg hNR.le hx.1
  let k:=⌊(N:ℝ)*x⌋₊
  have hk:(k:ℝ)≤(N:ℝ)*x:=Nat.floor_le hX
  have hk':(N:ℝ)*x<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have hNx:(N:ℝ)*x<(N:ℝ):=by nlinarith [mul_pos hNR (sub_pos.2 hx.2)]
  have hkN:k<N:=by exact_mod_cast hk.trans_lt hNx
  let j:Fin N:=⟨k,hkN⟩
  have hj:(j:ℝ)/(N:ℝ)≤x:=by
    exact (div_le_iff₀ hNR).2 (by change (k:ℝ)≤x*(N:ℝ);simpa [mul_comm] using hk)
  have hjy:(j:ℝ)/(N:ℝ)≤y:=not_lt.1 (fun h=>hj.not_gt ((hComp j).2 h))
  have hxU:x<((k:ℝ)+1)/(N:ℝ):=(lt_div_iff₀ hNR).2 (by simpa [mul_comm] using hk')
  have hyU:y<((k:ℝ)+1)/(N:ℝ):=by
    by_cases he:k+1=N
    · have heR:(k:ℝ)+1=(N:ℝ):=by exact_mod_cast he
      rw [heR,div_self hNR.ne'];exact hy.2
    · let j':Fin N:=⟨k+1,by omega⟩
      have hj':(j':ℝ)=(k:ℝ)+1:=by simp [j']
      have hX':x<(j':ℝ)/(N:ℝ):=by rw [hj'];exact hxU
      rw [←hj']
      exact (hComp j').1 hX'
  have hjR:(j:ℝ)=(k:ℝ):=rfl
  rw [hjR] at hj hjy
  apply abs_le.2
  constructor
  · have h:((k:ℝ)+1)/(N:ℝ)-(k:ℝ)/(N:ℝ)=1/(N:ℝ):=by ring
    linarith [hyU.le,hj,h]
  · have h:((k:ℝ)+1)/(N:ℝ)-(k:ℝ)/(N:ℝ)=1/(N:ℝ):=by ring
    linarith [hxU.le,hjy,h]

/-- Arbitrarily fine genuine root-lattice comparisons imply exact
angular separation, not merely a small finite error. -/
theorem actual_arbitrarily_fine_lattice_position_eq {x y:ℝ}
    (hx:x∈Ico (0:ℝ) 1)(hy:y∈Ico (0:ℝ) 1)
    (hComp:∀M:ℕ,∃N:ℕ,M≤N∧0<N∧
      ∀j:Fin N,(x<(j:ℝ)/(N:ℝ)↔y<(j:ℝ)/(N:ℝ))):x=y:=by
  by_contra hne
  have hD:0 < |x-y| :=abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨M,hM⟩:=exists_nat_gt (1/|x-y|)
  obtain ⟨N,hMN,hN,hC⟩:=hComp M
  have hNR:0<(N:ℝ):=by exact_mod_cast hN
  have hMN':(M:ℝ)≤(N:ℝ):=by exact_mod_cast hMN
  have hOne:1<(N:ℝ)*|x-y|:=(div_lt_iff₀ hD).1 (hM.trans_le hMN')
  have hMesh:=actual_same_lattice_position_mesh hN hx hy hC
  have hContra:|x-y| *(N:ℝ)≤1:=(le_div_iff₀ hNR).1 hMesh
  linarith

end GeneralMultibrot.ActualAKLSFineLatticeAngle
