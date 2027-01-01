/-
Actual angular tube pullback in the true degree-d Böttcher chart.
All preimage angles and heights are exact, not a symbolic sector model.
The theorem also verifies compact low-potential tube capture near a
landing and strict shrunk tube containment for a shared boundary ray.
-/
module
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.PrimitiveHullInversion
public import GeneralMultibrot.ActualDynamicalBoettcher
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
namespace GeneralMultibrot.ActualRayStripPullback

set_option maxHeartbeats 1500000

theorem stripExp_pow (q : ℝ×ℝ) (N : ℕ) :
    stripExp q ^ N = stripExp ((N:ℝ)*q.1,(N:ℝ)*q.2) := by
  rw [stripExp,← Complex.exp_nat_mul]
  change exp ((N:ℂ)*stripComplex q) = exp (stripComplex ((N:ℝ)*q.1,(N:ℝ)*q.2))
  congr 1
  apply Complex.ext <;> simp [stripComplex] <;> ring

noncomputable def physicalStrip {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (q : ℝ×ℝ) : ℂ :=
  globalChi d hd c (stripExp q)

theorem strip_round {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {q : ℝ×ℝ} (hq : 0<q.1) : (c,stripExp q) ∈ dynamicalRound d := by
  change Real.exp (greenPotential d c 0)<‖stripExp q‖
  rw [greenPotential_zero_of_mem hd hc,stripExp_norm,Real.exp_lt_exp]
  exact hq

theorem physicalStrip_domain {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {q : ℝ×ℝ} (hq : 0<q.1) : (c,physicalStrip hd c q) ∈ dynamicalDomain d := by
  change (c,globalChi d hd c (stripExp q)) ∈ dynamicalDomain d
  exact (globalChart d hd).chi_maps (c,stripExp q) (strip_round hd hc hq)

theorem physicalStrip_phi {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {q : ℝ×ℝ} (hq : 0<q.1) :
    globalPhi d hd c (physicalStrip hd c q)=stripExp q := by
  change globalPhi d hd c (globalChi d hd c (stripExp q))=stripExp q
  exact (globalChart d hd).phi_chi (c,stripExp q) (strip_round hd hc hq)

theorem physicalStrip_green {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {q : ℝ×ℝ} (hq : 0<q.1) : greenPotential d c (physicalStrip hd c q)=q.1 := by
  have h := (globalChart d hd).phi_norm _ (physicalStrip_domain hd hc hq)
  change ‖globalPhi d hd c (physicalStrip hd c q)‖ = _ at h
  rw [physicalStrip_phi hd hc hq,stripExp_norm,Real.exp_eq_exp] at h
  exact h.symm

theorem physicalStrip_fibers {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {q q' : ℝ×ℝ} (hq : 0<q.1) (hq' : 0<q'.1) :
    physicalStrip hd c q = physicalStrip hd c q' ↔ q.1=q'.1 ∧ ∃ j : ℤ,q'.2=q.2+j := by
  constructor
  · intro h
    have e := congrArg (globalPhi d hd c) h
    rw [physicalStrip_phi hd hc hq,physicalStrip_phi hd hc hq'] at e
    exact (stripExp_fibers q.2 q'.2 q.1 q'.1).mp e
  · intro h
    exact congrArg (globalChi d hd c) ((stripExp_fibers q.2 q'.2 q.1 q'.1).mpr h)

theorem physicalStrip_onto {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {z : ℂ} (hz : 0<greenPotential d c z) :
    ∃ q : ℝ×ℝ, 0<q.1 ∧ q.1=greenPotential d c z ∧ physicalStrip hd c q=z := by
  have hzD : (c,z)∈dynamicalDomain d := by
    change greenPotential d c 0 < greenPotential d c z
    rwa [greenPotential_zero_of_mem hd hc]
  have hφ : ‖globalPhi d hd c z‖ = Real.exp (greenPotential d c z) :=
    (globalChart d hd).phi_norm _ hzD
  have hφ0 : globalPhi d hd c z≠0 := by
    intro h; rw [h,norm_zero] at hφ; exact (Real.exp_pos _).ne' hφ.symm
  obtain ⟨q,hq,hq'⟩ := stripExp_onto hφ0
  rw [hφ,Real.log_exp] at hq
  refine ⟨q,hq.symm ▸ hz,hq,?_⟩
  change globalChi d hd c (stripExp q)=z
  rw [hq']; exact (globalChart d hd).chi_phi _ hzD

theorem physicalStrip_map {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {q : ℝ×ℝ} (hq : 0<q.1) :
    criticalIter d c (physicalStrip hd c q) =
      physicalStrip hd c ((d:ℝ)*q.1,(d:ℝ)*q.2) := by
  have h := (globalChart d hd).conjugacy _ (physicalStrip_domain hd hc hq)
  change globalPhi d hd c (criticalIter d c (physicalStrip hd c q)) =
    globalPhi d hd c (physicalStrip hd c q)^d at h
  rw [physicalStrip_phi hd hc hq,stripExp_pow] at h
  have hz : (c,criticalIter d c (physicalStrip hd c q))∈dynamicalDomain d := by
    change greenPotential d c 0 < greenPotential d c (criticalIter d c (physicalStrip hd c q))
    rw [greenPotential_zero_of_mem hd hc,greenPotential_step d hd,physicalStrip_green hd hc hq]
    positivity
  have h' := (globalChart d hd).chi_phi _ hz
  change globalChi d hd c (globalPhi d hd c (criticalIter d c (physicalStrip hd c q))) =
    criticalIter d c (physicalStrip hd c q) at h'
  rw [h] at h'
  exact h'.symm

theorem physicalStrip_iterate {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {q : ℝ×ℝ} (hq : 0<q.1) (n : ℕ) :
    (criticalIter d c)^[n] (physicalStrip hd c q) =
      physicalStrip hd c ((d:ℝ)^n*q.1,(d:ℝ)^n*q.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,physicalStrip_map hd hc (by
      change 0 < (d:ℝ)^n*q.1; positivity)]
    apply congrArg (physicalStrip hd c)
    apply Prod.ext <;> simp only [pow_succ] <;> ring

theorem continuousOn_physicalStrip {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d) :
    ContinuousOn (physicalStrip hd c) {q : ℝ×ℝ | 0<q.1} :=
  (globalChart d hd).chi_cont.comp (continuous_const.prodMk continuous_stripExp).continuousOn
    (fun q hq => strip_round hd hc hq)

/-- The actual closed angular tube at positive heights. -/
noncomputable def closedTube {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (a s t ε : ℝ) : Set ℂ :=
  physicalStrip hd c '' (Icc s t ×ˢ Icc (a-ε) (a+ε))

/-- The actual open angular tube at positive heights. -/
noncomputable def openTube {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (a s t ε : ℝ) : Set ℂ :=
  physicalStrip hd c '' (Ioo s t ×ˢ Ioo (a-ε) (a+ε))

theorem closedTube_compact {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {a s t ε : ℝ} (hs : 0<s) : IsCompact (closedTube hd c a s t ε) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((continuousOn_physicalStrip hd hc).mono (fun q hq => hs.trans_le hq.1.1))

/-- Exact physical preimage of a closed angular tube under the actual iterate:
    all angular lifts, including the integer deck translation, appear.
    Both heights and angular width divide by d^n. -/
theorem closedTube_preimage {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    (n : ℕ) {a s t ε : ℝ} (hs : 0<s) :
    ((criticalIter d c)^[n]) ⁻¹' closedTube hd c a s t ε =
      ⋃ j : ℤ, closedTube hd c ((a+j)/(d:ℝ)^n) (s/(d:ℝ)^n) (t/(d:ℝ)^n) (ε/(d:ℝ)^n) := by
  let D : ℝ := (d:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  ext z
  constructor
  · rintro ⟨q,hq,hqz⟩
    have hqpos : 0<q.1 := hs.trans_le hq.1.1
    have hG : greenPotential d c ((criticalIter d c)^[n] z)=q.1 := by
      rw [← hqz]; exact physicalStrip_green hd hc hqpos
    have hzG : 0<greenPotential d c z := by
      rw [greenPotential_iterate d hd] at hG
      exact pos_of_mul_pos_right (hG ▸ hqpos) hD.le
    obtain ⟨p,hp,_,hpz⟩ := physicalStrip_onto hd hc hzG
    have he : physicalStrip hd c (D*p.1,D*p.2) = physicalStrip hd c q := by
      rw [← physicalStrip_iterate hd hc hp n,hpz,hqz]
    obtain ⟨hh,j,hj⟩ := (physicalStrip_fibers hd hc (show 0<D*p.1 by positivity) hqpos).mp he
    change D*p.1=q.1 at hh
    change q.2=D*p.2+(j:ℝ) at hj
    refine mem_iUnion.mpr ⟨-j,⟨p,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,hpz⟩⟩
    · change s/D ≤ p.1
      exact (div_le_iff₀ hD).mpr (by rw [mul_comm,hh]; exact hq.1.1)
    · change p.1 ≤ t/D
      exact (le_div_iff₀ hD).mpr (by rw [mul_comm,hh]; exact hq.1.2)
    · change (a+((-j:ℤ):ℝ))/D - ε/D ≤ p.2
      rw [← sub_div,div_le_iff₀ hD,Int.cast_neg,mul_comm]
      linarith [hq.2.1]
    · change p.2 ≤ (a+((-j:ℤ):ℝ))/D+ε/D
      rw [← add_div,le_div_iff₀ hD,Int.cast_neg,mul_comm]
      linarith [hq.2.2]
  · intro hz
    obtain ⟨j,p,hp,hpz⟩ := mem_iUnion.mp hz
    have hp1 : 0<p.1 := (div_pos hs hD).trans_le hp.1.1
    let q : ℝ×ℝ := (D*p.1,D*p.2-j)
    have hq : q ∈ Icc s t ×ˢ Icc (a-ε) (a+ε) := by
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · exact (div_le_iff₀ hD).mp hp.1.1 |>.trans_eq (mul_comm _ _)
      · exact (mul_comm _ _).trans_le ((le_div_iff₀ hD).mp hp.1.2)
      · have hl := hp.2.1
        change (a+(j:ℝ))/D-ε/D ≤ p.2 at hl
        rw [← sub_div,div_le_iff₀ hD,mul_comm] at hl
        change a-ε ≤ D*p.2-j
        linarith
      · have hu := hp.2.2
        change p.2 ≤ (a+(j:ℝ))/D+ε/D at hu
        rw [← add_div,le_div_iff₀ hD,mul_comm] at hu
        change D*p.2-j ≤ a+ε
        linarith
    refine ⟨q,hq,?_⟩
    rw [← hpz,physicalStrip_iterate hd hc hp1]
    exact (physicalStrip_fibers hd hc (show 0<q.1 by dsimp [q]; positivity)
      (show 0<D*p.1 by positivity)).mpr ⟨rfl,j,by dsimp [q]; ring⟩

/-- If a marked ray segment stays inside the landing disk, compactness
    allows an entire small physical angular tube around that segment to
    stay in the disk. No boundary continuity of the full Julia set is used. -/
theorem exists_low_tube_capture {d : ℕ} (hd : 2 ≤ d) {c : ℂ} (hc : c∈multibrotSet d)
    {a s t : ℝ} (hs : 0<s) {y : ℂ} {ρ : ℝ}
    (hseg : ∀ g∈Icc s t, physicalStrip hd c (g,a) ∈ ball y ρ) :
    ∃ ε>0, closedTube hd c a s t ε ⊆ ball y ρ := by
  let P : Set (ℝ×ℝ) := Icc s t ×ˢ {a}
  let O : Set (ℝ×ℝ) := {q : ℝ×ℝ | 0<q.1} ∩ (physicalStrip hd c) ⁻¹' ball y ρ
  have hP : IsCompact P := isCompact_Icc.prod isCompact_singleton
  have hO : IsOpen O := (continuousOn_physicalStrip hd hc).isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_fst) isOpen_ball
  have hPO : P ⊆ O := by
    rintro ⟨g,b⟩ ⟨hg,hb⟩
    have hb' : b=a := hb
    subst b
    exact ⟨hs.trans_le hg.1,hseg g hg⟩
  obtain ⟨δ,hδ,hδO⟩ := hP.exists_cthickening_subset_open hO hPO
  refine ⟨δ,hδ,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have hp : (q.1,a) ∈ P := ⟨hq.1,rfl⟩
  have hdist : dist q (q.1,a) ≤ δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_le_iff]
    exact ⟨hδ.le,abs_le.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩⟩
  exact (hδO (mem_cthickening_of_dist_le q (q.1,a) δ P hp hdist)).2

/-- A pulled-back tube on an unchanged boundary angle is strictly inside
    the widened raw tube, except for its low-height portion which is
    swallowed by the landing disk. This is the exact shared-ray arc
    compact-capture step, with positive strip widths retained. -/
theorem closed_shared_tube_captured {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {n : ℕ} (hn : 0<n)
    {a s t ε : ℝ} (hs : 0<s) (hst : s<t) (hε : 0<ε)
    {y : ℂ} {ρ : ℝ}
    (hlo : closedTube hd c a (s/(d:ℝ)^n) s (ε/(d:ℝ)^n) ⊆ ball y ρ) :
    closedTube hd c a (s/(d:ℝ)^n) (t/(d:ℝ)^n) (ε/(d:ℝ)^n) ⊆
      ball y ρ ∪ openTube hd c a s t ε := by
  let D : ℝ := (d:ℝ)^n
  have hD1 : 1<D := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hD : 0<D := zero_lt_one.trans hD1
  have hεsmall : ε/D<ε := (div_lt_iff₀ hD).mpr (by nlinarith)
  have htSmall : t/D<t := (div_lt_iff₀ hD).mpr (by nlinarith)
  rintro _ ⟨q,hq,rfl⟩
  by_cases hqLow : q.1≤s
  · exact Or.inl (hlo ⟨q,⟨⟨hq.1.1,hqLow⟩,hq.2⟩,rfl⟩)
  · refine Or.inr ⟨q,⟨⟨lt_of_not_ge hqLow,hq.1.2.trans_lt htSmall⟩,⟨?_,?_⟩⟩,rfl⟩
    · linarith [hq.2.1]
    · linarith [hq.2.2]

end GeneralMultibrot.ActualRayStripPullback
