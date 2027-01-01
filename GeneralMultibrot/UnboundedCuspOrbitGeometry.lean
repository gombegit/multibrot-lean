/-
Private GeneralMultibrot research development.
Actual d-dependent finite-orbit puncture geometry for cusp
transport (Jaswal Lemma 2.4(b), Proposition 2.6).
The degree-sensitive root-of-unity fan and postcritical distance
estimates are proved from the actual unicritical polynomial.
-/
module
public import GeneralMultibrot.UnboundedLargeIsolationTransport

@[expose] public section
noncomputable section
open Set Metric Complex Function
namespace GeneralMultibrot.UnboundedCuspOrbitGeometry
open GeneralMultibrot.Levin GeneralMultibrot.ActualShortestPortraitSector

def marks (d p : ℕ) (c z : ℂ) : Set ℂ :=
  range (fun i : Fin p=>orbitPoint d c z i)

def premarks (d : ℕ) (c : ℂ) (B : Set ℂ) : Set ℂ :=
  (fun w : ℂ=>w^d+c) ⁻¹' insert c B

/-- The actual minimum and second minimum orbit moduli. The latter
is attained at a distinct phase; no angular restriction is made. -/
structure MinPair (d p : ℕ) (c z : ℂ) (R : ℝ) : Prop where
  nonzero : z≠0
  minimum : ∀ j<p,‖z‖≤‖orbitPoint d c z j‖
  second : ∀ j<p,0<j→R≤‖orbitPoint d c z j‖
  attained : ∃ j<p,0<j ∧ ‖orbitPoint d c z j‖=R

theorem marks_mem {d p : ℕ} {c z : ℂ} (hp : PeriodicPointOfPeriod d c z p) (j : ℕ) :
    orbitPoint d c z j∈marks d p c z :=
  ⟨⟨j%p,Nat.mod_lt _ hp.1⟩,(orbitPoint_mod_period hp j).symm⟩

theorem marks_pred {d p : ℕ} {c z w : ℂ} (hp : PeriodicPointOfPeriod d c z p)
    (hw : w∈marks d p c z) : ∃ j<p,w=orbitPoint d c z (j+1) := by
  obtain ⟨i,rfl⟩ := hw
  by_cases h : i.val=0
  · refine ⟨p-1,by have := hp.1;omega,?_⟩
    change orbitPoint d c z i.val=_
    rw [h,orbitPoint_zero,Nat.sub_add_cancel (by have := hp.1;omega),hp.2]
  · refine ⟨i.val-1,by have := i.isLt;omega,?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)]

theorem marks_dist_to_criticalValue {d : ℕ} (hd : 2≤d) {p : ℕ} {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) {R : ℝ} (hR : MinPair d p c z R) :
    c∉marks d p c z ∧
      infDist c (marks d p c z)=‖z‖^d ∧
      ‖c-orbitPoint d c z 1‖=‖z‖^d := by
  have hh (j : ℕ) : ‖c-orbitPoint d c z (j+1)‖=‖orbitPoint d c z j‖^d := by
    rw [orbitPoint_succ,show c-(orbitPoint d c z j^d+c)=-(orbitPoint d c z j)^d by ring,norm_neg,norm_pow]
  have hmin : ∀ w∈marks d p c z,‖z‖^d≤‖c-w‖ := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := marks_pred hp.periodic hw
    rw [hh]
    gcongr
    exact hR.minimum j hj
  have hc : c∉marks d p c z := by
    intro h
    have ht := hmin c h
    rw [sub_self,norm_zero] at ht
    exact (not_le_of_gt (pow_pos (norm_pos_iff.2 hR.nonzero) d)) ht
  have hb1 : ‖c-orbitPoint d c z 1‖=‖z‖^d := by simpa using hh 0
  refine ⟨hc,?_,hb1⟩
  apply le_antisymm
  · rw [←hb1,←dist_eq_norm]
    exact infDist_le_dist_of_mem (marks_mem hp.periodic 1)
  · rw [le_infDist ⟨_,marks_mem hp.periodic 1⟩]
    intro w hw
    rw [dist_eq_norm]
    exact hmin w hw

/-- Actual rotated puncture fan in degree d. No quadratic
substitution or assumed combinatorial orbit correspondence. -/
theorem actual_puncture_preimage_fan {d : ℕ} (hd : 2≤d) {p : ℕ} {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) {R : ℝ} (hR : MinPair d p c z R) :
    premarks d c (marks d p c z)=
      {0}∪{w : ℂ|∃ b∈marks d p c z,∃ u : ℂ,u^d=1 ∧ w=u*b} := by
  ext w
  change w^d+c∈insert c (marks d p c z) ↔ _
  rw [mem_insert_iff]
  constructor
  · rintro (h|h)
    · have hh : w^d=0 := add_right_cancel (by simpa using h : w^d+c=0+c)
      have hw : w=0 := (pow_eq_zero_iff (show d≠0 by omega)).1 hh
      exact Or.inl (by simp [hw])
    · obtain ⟨j,hj,hj'⟩ := marks_pred hp.periodic h
      let b := orbitPoint d c z j
      have hb : b≠0 := norm_pos_iff.1 ((norm_pos_iff.2 hR.nonzero).trans_le (hR.minimum j hj))
      have hpow : w^d=b^d := by
        rw [orbitPoint_succ] at hj'
        exact add_right_cancel hj'
      right
      refine ⟨b,marks_mem hp.periodic j,w/b,?_,?_⟩
      · rw [div_pow,hpow,div_self (pow_ne_zero _ hb)]
      · field_simp
  · rintro (h|⟨b,hb,u,hu,rfl⟩)
    · left
      have hw : w=0 := mem_singleton_iff.1 h
      rw [hw,zero_pow (by omega : d≠0),zero_add]
    · right
      rw [mul_pow,hu,one_mul]
      obtain ⟨j,rfl⟩ := hb
      rw [←orbitPoint_succ]
      exact marks_mem hp.periodic _

/-- Spacing at the actual first postcritical mark, with degree-d
powers of the two orbit moduli. This is precisely the degree
dependence needed for the growing initial cusp disk. -/
theorem postcritical_spacing {d : ℕ} (hd : 2≤d) {p : ℕ} {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) {R : ℝ} (hR : MinPair d p c z R) :
    R^d-‖z‖^d≤ infDist (orbitPoint d c z 1) (marks d p c z\{orbitPoint d c z 1}) ∧
      infDist (orbitPoint d c z 1) (marks d p c z\{orbitPoint d c z 1})≤R^d+‖z‖^d := by
  have hnonneg : 0≤R := by obtain ⟨j,hj,hj0,hjR⟩:=hR.attained;rw [←hjR];exact norm_nonneg _
  have hneq : ∀ j<p,0<j → orbitPoint d c z (j+1)≠orbitPoint d c z 1 := by
    intro j hj hj0 hh
    have hp2 : 1<p := by omega
    have hsep := orbitPoint_fin_injective hp
    let i : Fin p := ⟨(j+1)%p,Nat.mod_lt _ hp.1⟩
    let k : Fin p := ⟨1,hp2⟩
    have he : i=k := hsep (by
      change orbitPoint d c z ((j+1)%p)=orbitPoint d c z 1
      rw [←orbitPoint_mod_period hp.periodic (j+1)]
      exact hh)
    have hval := congrArg Fin.val he
    change (j+1)%p=1 at hval
    by_cases h : j+1=p
    · rw [h,Nat.mod_self] at hval;omega
    · rw [Nat.mod_eq_of_lt (by omega : j+1<p)] at hval;omega
  obtain ⟨j,hj,hj0,hjr⟩ := hR.attained
  have hmem : orbitPoint d c z (j+1)∈marks d p c z\{orbitPoint d c z 1} :=
    ⟨marks_mem hp.periodic _,hneq j hj hj0⟩
  constructor
  · rw [le_infDist ⟨_,hmem⟩]
    intro w hw
    obtain ⟨i,hi,hEq⟩ := marks_pred hp.periodic hw.1
    have hi0 : 0 < i := by
      by_contra! h
      have hi' : i=0 := by omega
      apply hw.2
      rw [hEq,hi'];rfl
    rw [hEq,dist_eq_norm,orbitPoint_succ d c z i,show orbitPoint d c z 1=z^d+c by simp [orbitPoint_succ],
      add_sub_add_right_eq_sub]
    have hpow : R^d≤‖orbitPoint d c z i‖^d := by gcongr;exact hR.second i hi hi0
    have hh := norm_sub_norm_le (orbitPoint d c z i^d) (z^d)
    rw [norm_pow,norm_pow,norm_sub_rev] at hh
    linarith
  · calc
      _≤dist (orbitPoint d c z 1) (orbitPoint d c z (j+1)) := infDist_le_dist_of_mem hmem
      _≤_ := by
        rw [dist_eq_norm,orbitPoint_succ d c z j,show orbitPoint d c z 1=z^d+c by simp [orbitPoint_succ],
          add_sub_add_right_eq_sub]
        exact (norm_sub_le _ _).trans (by rw [norm_pow,norm_pow,hjr,add_comm])

/-- At the minimum phase, the next mark has radius at least R, so
the original cusp spacing has lower bound R−r. -/
theorem critical_spacing_lower {d p : ℕ} {c z : ℂ}
    (hp : ExactPeriodicPoint d c z p) {R : ℝ} (hR : MinPair d p c z R) :
    R-‖z‖≤ infDist z (marks d p c z\{z}) := by
  obtain ⟨j,hj,hj0,hjr⟩ := hR.attained
  have hne : orbitPoint d c z j≠z := by
    intro h
    let i : Fin p := ⟨j,hj⟩
    let k : Fin p := ⟨0,hp.1⟩
    have he : i=k := orbitPoint_fin_injective hp (by simpa [i,k] using h)
    have hv := congrArg Fin.val he
    exact (Nat.ne_of_gt hj0) hv
  have hE : (marks d p c z\{z}).Nonempty := ⟨_,⟨marks_mem hp.periodic j,hne⟩⟩
  rw [le_infDist hE]
  intro w hw
  obtain ⟨i,hi⟩ := hw.1
  have hi0 : 0 < i.val := by
    by_contra! he
    have hi' : i.val=0 := by omega
    apply hw.2
    rw [←hi]
    change orbitPoint d c z i.val=z
    rw [hi',orbitPoint_zero]
  rw [←hi,dist_eq_norm]
  have hh := norm_sub_norm_le (orbitPoint d c z i) z
  rw [norm_sub_rev] at hh
  linarith [hR.second i i.isLt hi0]

end GeneralMultibrot.UnboundedCuspOrbitGeometry
