/-
Actual monodromy obstruction: if no phase ray of a periodic orbit lands at a
boundary parameter, the corresponding repelling landing branch moves
continuously on a complete small punctured disk and hence cannot switch
from a repelling to an attracting algebraic branch.
-/
module
public import GeneralMultibrot.PeriodicLandingMotionAllParameters
public import GeneralMultibrot.PeriodicParameterLanding
public import GeneralMultibrot.RepellingAccessFinish
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.PeriodicParameterLanding GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.RepellingRayStability
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher

namespace GeneralMultibrot.PeriodicLandingMonodromy
set_option maxHeartbeats 800000

/-- The forbidden phase parameter set is exactly the true exterior parameter ray. -/
theorem phaseParameters_eq_ray {d : ℕ} (hd : 2≤d) (E : ExteriorData d)
    (hE : ∀ c,E.chart c=parameterPhi d hd c) {u : ℂ} (hu : ‖u‖=1) :
    phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u=ParameterRaysCore.rayPt E u '' Ioi 0 := by
  ext c
  constructor
  · intro hc
    refine ⟨greenPotential d c 0,greenPotential_pos_of_not_mem hd hc.1,?_⟩
    have hs : c∈E.chart.source := by rw [E.source_eq];exact hc.1
    have he := E.chart.left_inv hs
    rw [hE] at he
    have hEq : parameterPhi d hd c = (Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u := hc.2
    unfold ParameterRaysCore.rayPt
    rw [← hEq]
    exact he
  · rintro ⟨t,ht,rfl⟩
    exact actual_parameter_ray_in_phase hd E hE hu ht

/-- If no ray in the finite angle orbit lands at c₀, the actual repelling
landing domain contains a full punctured neighborhood of c₀. -/
theorem eventually_landingDomain_of_no_ray {d : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {m : ℕ} (hm : 0<m) (hper : u^(d^m)=u)
    (hNo : ¬∃ i : ℕ,Tendsto (ParameterRaysCore.rayPt E (u^(d^i))) (𝓝[>] 0) (𝓝 c₀)) :
    ∀ᶠ c in 𝓝[≠] c₀,c∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u m := by
  have hPhaseClosure (i : Fin m) : c₀∉closure
      (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val))) := by
    have hui : ‖u^(d^i.val)‖=1 := by rw [norm_pow,hu,one_pow]
    have hpi : (u^(d^i.val))^(d^m)=u^(d^i.val) := by
      rw [← pow_mul,mul_comm, pow_mul,hper]
    obtain ⟨c,hc,_,hland⟩ := actual_periodic_parameter_ray_lands hd E hE hui hm hpi
    rw [phaseParameters_eq_ray hd E hE hui,← closedRay_eq_closure hd E hui hland]
    intro hz
    have he : c₀∈({c}:Set ℂ) := by
      rw [← closedRay_inter_multibrot hd E hui hland];exact ⟨hc₀,hz⟩
    exact hNo ⟨i.val,(mem_singleton_iff.1 he).symm ▸ hland⟩
  have hPhase : ∀ᶠ c in 𝓝 c₀,∀ i : Fin m,c∉phaseParameters d
      (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val)) := by
    apply Filter.eventually_all.2
    intro i
    have h : ∀ᶠ c in 𝓝 c₀,c∉closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) (u^(d^i.val))) :=
      isClosed_closure.isOpen_compl.mem_nhds (hPhaseClosure i)
    exact h.mono fun _ hx hbad=>hx (subset_closure hbad)
  let S : Set ℂ := {c | ∃ z,PeriodicPointOfPeriod d c z m ∧ cycleMultiplier d c z m=1}
  have hS : S.Finite := finite_parameters_of_period_multiplier hd hm 1
  have hne : c₀∉S \ {c₀} := by simp
  have havoid : ∀ᶠ c in 𝓝 c₀,c∉S \ {c₀} := (hS.sdiff (t:={c₀})).isClosed.isOpen_compl.mem_nhds hne
  filter_upwards [hPhase.filter_mono nhdsWithin_le_nhds,havoid.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with c hphase havoid hcc
  refine ⟨?_,?_⟩
  · intro i
    rw [periodic_phase_mod hd hper i]
    exact hphase ⟨i%m,Nat.mod_lt _ hm⟩
  · intro hbad
    exact havoid ⟨hbad,hcc⟩

/-- A genuine connected punctured disk in the complex plane, proved via
a radial homeomorphism from the punctured whole plane. -/
theorem isPreconnected_punctured_ball (c : ℂ) {r : ℝ} (hr : 0<r) :
    IsPreconnected (ball c r \ {c}) := by
  let F : ℂ→ℂ := fun z=>c+(r/(1+‖z‖))•z
  have hF : Continuous F := by
    unfold F
    exact continuous_const.add ((continuous_const.div (continuous_const.add continuous_norm)
      (fun z=>ne_of_gt (show (0:ℝ)<1+‖z‖ by positivity))).smul continuous_id)
  have hC : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0).isPreconnected
  have he : F '' ({0}ᶜ : Set ℂ)=ball c r \ {c} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hzn : z≠0 := hz
      have hp : 0<r/(1+‖z‖) := by positivity
      constructor
      · rw [mem_ball,dist_eq_norm]
        simp only [F,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp.le]
        rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<1+‖z‖)]
        nlinarith
      · change F z≠c
        intro h
        have hh : (r/(1+‖z‖))•z=0 := by simpa [F] using h
        exact hzn ((smul_eq_zero.1 hh).resolve_left hp.ne')
    · rintro ⟨hy,hyne⟩
      have hy' : ‖y-c‖<r := by simpa [mem_ball,dist_eq_norm] using hy
      have hden : 0<r-‖y-c‖ := sub_pos.2 hy'
      let z : ℂ := (1/(r-‖y-c‖))•(y-c)
      have hz : z≠0 := smul_ne_zero (by positivity) (sub_ne_zero.2 hyne)
      refine ⟨z,hz,?_⟩
      have hzN : ‖z‖=‖y-c‖/(r-‖y-c‖) := by
        dsimp [z]
        rw [norm_mul,norm_real,Real.norm_of_nonneg (by positivity),one_div,inv_mul_eq_div]
      have hs : r/(1+‖z‖)*(1/(r-‖y-c‖))=1 := by
        rw [hzN]
        field_simp
        <;> nlinarith
      change c+(r/(1+‖z‖))•((1/(r-‖y-c‖))•(y-c))=y
      rw [smul_smul,hs,one_smul]
      abel
  rw [← he]
  exact hC.image _ hF.continuousOn

/-- On a preconnected family of actual simple m-periodic roots, a continuous
actual ray landing branch that coincides once coincides everywhere. -/
theorem branch_agreement_of_preconnected {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {d m : ℕ} {P Z W : A→ℂ} (hP : Continuous P) (hZ : Continuous Z) (hW : Continuous W)
    (hFixedZ : ∀ a,orbitPoint d (P a) (Z a) m=Z a)
    (hFixedW : ∀ a,orbitPoint d (P a) (W a) m=W a)
    (hSimple : ∀ a,cycleMultiplier d (P a) (W a) m≠1)
    (a₀ : A) (ha₀ : Z a₀=W a₀) : ∀ a,Z a=W a := by
  let S : Set A := {a|Z a=W a}
  have hSClosed : IsClosed S := isClosed_eq hZ hW
  have hSOpen : IsOpen S := by
    apply isOpen_iff_mem_nhds.2
    intro a ha
    have he : Z a=W a := ha
    have hSec : Continuous (fun a=>secant d (P a) (Z a) (W a) m) :=
      (continuous_secant_joint d m).comp (hP.prodMk (hZ.prodMk hW))
    have hs : secant d (P a) (Z a) (W a) m≠1 := by rw [he,secant_diagonal];exact hSimple a
    filter_upwards [hSec.continuousAt.tendsto.eventually_ne hs] with b hb
    have hf := secant_sub_identity d (P b) (Z b) (W b) m
    rw [hFixedZ b,hFixedW b] at hf
    change Z b=W b
    by_contra hn
    apply hb
    have hne : Z b-W b≠0 := sub_ne_zero.2 hn
    apply mul_left_cancel₀ hne
    rw [← hf,mul_one]
  have hClopen : IsClopen S := ⟨hSClosed,hSOpen⟩
  have hAll : S=univ := (isClopen_iff.1 hClopen).resolve_left (fun h=>by
    have ha : a₀∈S := ha₀
    rw [h] at ha
    exact ha)
  intro a
  have ha : a∈S := by rw [hAll];exact mem_univ _
  exact ha

end GeneralMultibrot.PeriodicLandingMonodromy
