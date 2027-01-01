/- Actual coordinate family and intrinsic delay at every physical
superattracting center. Heights are d^{-s}; no fixed parameter scale. -/
module
public import GeneralMultibrot.UnboundedActualRadiusPhaseShift
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.ActualLogRayDepth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.UnboundedActualRadiusDelayStep GeneralMultibrot.UnboundedActualRadiusPhaseShift
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.UnboundedActualCenterDelayModel
set_option maxHeartbeats 1700000

def level (d:ℕ) (s:ℝ):ℝ:=(d:ℝ)^(-s)

lemma level_pos {d:ℕ} (hd:2 ≤ d) (s:ℝ):0 < level d s:=Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _

lemma level_shift {d n:ℕ} (hd:2 ≤ d) (s:ℝ):level d (s+n)=level d s/(d:ℝ)^n:=by
  unfold level
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have he:(d:ℝ)^(-(n:ℝ))=((d:ℝ)^n)⁻¹:=by rw [Real.rpow_neg hdR.le,Real.rpow_natCast]
  rw [neg_add,Real.rpow_add hdR,he,div_eq_mul_inv]

structure Data (d n:ℕ) (c:ℂ) where
  hd : 2≤d
  G : MarkedPhaseFamily d n c
  A' : ∀ (t:ℝ) (j:ℕ), 0<t→DiskCoordinates {z:ℂ|greenPotential d c z<t}
      (orbitPoint d c 0 j)

theorem exists_data {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n):Nonempty (Data d n c):=by
  classical
  obtain ⟨G⟩:=actual_marked_phase_family hd hc
  have h:∀ (t:ℝ) (j:ℕ),0<t→Nonempty (DiskCoordinates {z:ℂ|greenPotential d c z<t}
      (orbitPoint d c 0 j)):=by
    intro t j ht
    apply actual_equipotential_disk_coordinates hd hc.mem_multibrotSet ht
    have hK:orbitPoint d c 0 j∈filledJuliaSet d c:=interior_subset
      (center_orbit_interior hd hc.periodic.1 hc.periodic.2 j)
    rw [greenPotential_zero_of_mem_filled hd hK]
    exact ht
  exact ⟨⟨hd,G,fun t j ht=>Classical.choice (h t j ht)⟩⟩

variable {d n:ℕ} {c:ℂ}

noncomputable def Data.A (M:Data d n c) (s:ℝ) (j:ℕ):DiskCoordinates {z:ℂ|greenPotential d c z<level d s}
    (orbitPoint d c 0 j):=M.A' (level d s) j (level_pos M.hd s)

noncomputable def Data.r (M:Data d n c) (j:ℕ):ℝ:=‖deriv (M.G.H j) 0‖
noncomputable def Data.R (M:Data d n c) (s:ℝ) (j:ℕ):ℝ:=‖deriv (M.A s j).φ 0‖
noncomputable def Data.ups (M:Data d n c) (s:ℝ) (j:ℕ):ℝ:=Real.log (M.R s j/M.r j)

lemma Data.radius_congr (M:Data d n c) {s t:ℝ} (j:ℕ) (ht:0<t) (he:level d s=t):
    M.R s j=‖deriv (M.A' t j ht).φ 0‖:=by
  subst t
  rfl

lemma Data.r_pos (M:Data d n c) {j:ℕ} (hj:j < n):0 < M.r j:=by
  obtain ⟨D,hD⟩:=M.G.chart j hj.le
  unfold Data.r
  rw [hD]
  exact norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.holo D.bijInner.injOn (mem_ball_self one_pos))

lemma Data.R_pos (M:Data d n c) (s:ℝ) (j:ℕ):0 < M.R s j:=
  norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (M.A s j).φd
    (M.A s j).φb.injOn (mem_ball_self one_pos))

lemma Data.step (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n) (s:ℝ) {j:ℕ} (hj:j < n):
    0 ≤ M.ups s j ∧ (d:ℝ)*M.ups (s+n) j ≤ M.ups s j:=by
  have h:=actual_center_radius_delay_step hd hc M.G hj (level_pos hd s) (M.A s j)
    (M.A' (level d s/(d:ℝ)^n) j (div_pos (level_pos hd s) (by positivity)))
  constructor
  · exact h.2.2.2.1
  · have hR:=M.radius_congr j (div_pos (level_pos hd s) (show 0<(d:ℝ)^n by positivity)) (level_shift hd (n:=n) s)
    unfold Data.ups
    rw [hR]
    exact h.2.2.2.2.2

lemma Data.ups_nonneg (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n) (s:ℝ) {j:ℕ} (hj:j < n):
    0 ≤ M.ups s j:=(M.step hd hc s hj).1

lemma Data.ups_mono (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n) {s t:ℝ} (hst:s ≤ t)
    {j:ℕ} (hj:j < n):M.ups t j ≤ M.ups s j:=by
  have hzK:orbitPoint d c 0 j∈filledJuliaSet d c:=interior_subset
    (center_orbit_interior hd hc.periodic.1 hc.periodic.2 j)
  have hz:greenPotential d c (orbitPoint d c 0 j)=0:=greenPotential_zero_of_mem_filled hd hzK
  have hMap:MapsTo id {z:ℂ|greenPotential d c z < level d t} {z:ℂ|greenPotential d c z < level d s}:=by
    intro z hz'
    exact hz'.trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega)) (by linarith))
  have hRad:=radius_mul_le (actual_green_sublevel_properties hd hc.mem_multibrotSet (level_pos hd s)).1
    (show orbitPoint d c 0 j∈{z:ℂ|greenPotential d c z < level d s} from by rw [mem_setOf_eq,hz];exact level_pos hd s)
    (M.A t j) (M.A s j) differentiable_id hMap rfl
  have hRad':M.R t j ≤ M.R s j:=by simpa [Data.R] using hRad
  exact Real.log_le_log (div_pos (M.R_pos _ _) (M.r_pos hj))
    (div_le_div_of_nonneg_right hRad' (M.r_pos hj).le)

lemma Data.iterate_step (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n) (s:ℝ) {j:ℕ} (hj:j < n) (l:ℕ):
    (d:ℝ)^l*M.ups (s+l*n) j ≤ M.ups s j:=by
  induction l with
  | zero=>simp
  | succ l ih=>
    rw [Nat.cast_succ,pow_succ]
    have h:=M.step hd hc (s+(l:ℝ)*n) hj
    have h1:=mul_le_mul_of_nonneg_left h.2 (show 0 ≤ (d:ℝ)^l by positivity)
    have he:s+((l:ℝ)+1)*n=s+(l:ℝ)*n+n:=by ring
    rw [he]
    rw [←mul_assoc] at h1
    exact h1.trans ih

/-- Every physical center admits a finite integer start depth, from the
true d-fold radius decay alone; this is not the uniform chain estimate. -/
lemma Data.exists_delay (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n):
    ∃ l:ℕ,4 ≤ l ∧ M.ups ((l:ℝ)*n) 0 ≤ Real.log 2:=by
  have hdR:(1:ℝ) < d:=by exact_mod_cast (show 1 < d by omega)
  obtain ⟨l,hl⟩:=((tendsto_pow_atTop_atTop_of_one_lt hdR).eventually_ge_atTop
    (M.ups 0 0/Real.log 2)).exists
  let j:=max l 4
  have hJ:4 ≤ j:=le_max_right _ _
  have hl' :(d:ℝ)^l ≤ (d:ℝ)^j:=pow_le_pow_right₀ hdR.le (le_max_left _ _)
  have h:=M.iterate_step hd hc 0 hc.1 j
  rw [zero_add] at h
  refine ⟨j,hJ,?_⟩
  have hlog:=Real.log_pos one_lt_two
  have hUpper:=((div_le_iff₀ hlog).1 hl).trans (mul_le_mul_of_nonneg_right hl' hlog.le)
  exact (le_of_mul_le_mul_left (by simpa [mul_comm] using h.trans hUpper) (by positivity))

noncomputable def Data.delay (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n):ℕ:=Nat.find (M.exists_delay hd hc)

lemma Data.delay_spec (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n):
    4 ≤ M.delay hd hc ∧ M.ups ((M.delay hd hc:ℝ)*n) 0 ≤ Real.log 2:=Nat.find_spec (M.exists_delay hd hc)

lemma Data.delay_le (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n) {l:ℕ}
    (hl:4 ≤ l) (h:M.ups ((l:ℝ)*n) 0 ≤ Real.log 2):M.delay hd hc ≤ l:=Nat.find_min' _ ⟨hl,h⟩

/-- An exterior point on the exact height of the least delay with
physical size at most 3 times the actual internal conformal radius. -/
lemma Data.exterior (M:Data d n c) (hd:2 ≤ d) (hc:IsCenter d c n):
    ∃ y:ℂ,greenPotential d c y=level d ((M.delay hd hc:ℝ)*n) ∧ ‖y‖ ≤ 3*M.r 0:=by
  let s:ℝ:=(M.delay hd hc:ℝ)*n
  let A:=M.A s 0
  have hr:=M.r_pos hc.1
  have hR:=M.R_pos s 0
  have h0:greenPotential d c 0=0:=greenPotential_zero_of_mem hd hc.mem_multibrotSet
  have hL:=level_pos hd s
  have hRad:M.R s 0 ≤ 2*M.r 0:=
    (div_le_iff₀ hr).1 ((Real.log_le_log_iff (div_pos hR hr) two_pos).1 (M.delay_spec hd hc).2)
  have hG:IsOpen {z:ℂ|greenPotential d c z < level d s}:=(actual_green_sublevel_properties hd hc.mem_multibrotSet hL).1
  have h0M:(0:ℂ)∈{z:ℂ|greenPotential d c z < level d s}:=by rw [mem_setOf_eq,h0];exact hL
  have hφ0:A.φ 0=0:=A.φ0
  have hψ0:A.ψ 0=0:=A.ψ0
  have hEx:¬ball (0:ℂ) (3*M.r 0)⊆{z:ℂ|greenPotential d c z < level d s}:=by
    intro hSub
    have hDer:=Complex.norm_deriv_le_div_of_mapsTo_ball (R₂:=1)
      (A.ψd.mono hSub) (fun z hz=>by rw [hψ0];exact ball_subset_closedBall (A.ψb.mapsTo (hSub hz))) (show 0 < 3*M.r 0 by positivity)
    rw [DiskCoordinates.inverse_derivative_norm hG h0M A] at hDer
    change 1/M.R s 0 ≤ 1/(3*M.r 0) at hDer
    have h:= (one_div_le_one_div hR (by positivity:0 < 3*M.r 0)).1 hDer
    linarith
  obtain ⟨y₁,hy₁,hy₁G⟩:=not_subset.1 hEx
  change ¬greenPotential d c y₁ < level d s at hy₁G
  have hC:ContinuousOn (fun t:ℝ=>greenPotential d c ((t:ℂ)*y₁)) (Icc 0 1):=
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk (by fun_prop))).continuousOn
  obtain ⟨t,ht,htG⟩:=intermediate_value_Icc zero_le_one hC (show level d s∈Icc _ _ from by
    simp only [ofReal_zero,zero_mul,ofReal_one,one_mul,h0]
    exact ⟨hL.le,le_of_not_gt hy₁G⟩)
  refine ⟨(t:ℂ)*y₁,htG,?_⟩
  rw [norm_mul,norm_real,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (mem_ball_zero_iff.1 hy₁).le

/-- Recover a fixed logarithmic Böttcher coordinate for a genuine
point at positive Green height. -/
lemma actual_log_coordinate {d:ℕ} (hd:2 ≤ d) {c y:ℂ} (hc:c∈multibrotSet d)
    (hy:0 < greenPotential d c y):∃ S:ℂ, S.re=greenPotential d c y ∧ logRay d hd c S=y:=by
  have h0:=greenPotential_zero_of_mem hd hc
  have hyD:(c,y)∈dynamicalDomain d:=by change greenPotential d c 0 < greenPotential d c y;rw [h0];exact hy
  let w:=globalPhi d hd c y
  have hwn:‖w‖=Real.exp (greenPotential d c y):=(globalChart d hd).phi_norm _ hyD
  have hw:w≠0:=norm_pos_iff.1 (hwn.symm ▸ Real.exp_pos _)
  refine ⟨Complex.log w,?_,?_⟩
  · rw [Complex.log_re,hwn,Real.log_exp]
  · unfold logRay
    rw [Complex.exp_log hw]
    exact (globalChart d hd).chi_phi _ hyD

end GeneralMultibrot.UnboundedActualCenterDelayModel
