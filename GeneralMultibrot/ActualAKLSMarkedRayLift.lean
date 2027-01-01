/- Exact physical ray marking of genuine globally normalized
unicritical QC lifts. The single high exterior normalization
propagates down every entire pulled ray. No boundary local
connectivity or symbolic lift assumption is used. -/
module
public import GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualPuzzlePullbackRecurrence
namespace GeneralMultibrot.ActualAKLSMarkedRayLift
set_option maxHeartbeats 3200000

def exactRayMark (d:ℕ)(hd:2≤d)(a c:ℂ)(A:Set ℂ)(H:ℂ→ℂ):Prop:=
  ∀u∈A,∀t:ℝ,0<t→H (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
    rayPt (fun p=>globalChi d hd p.1 p.2) c u t

/-- Given actual full ray marking at one depth, a genuine normalized
critical lift preserves every true ray at its next pulled depth. -/
theorem actual_QC_lift_preserves_pulled_rays {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {H J:ℂ→ℂ}(hJ:IsHomeomorph J)
    (hConj:∀z:ℂ,criticalIter d c (J z)=H (criticalIter d a z))
    {s:ℝ}(hs:0<s)(hExt:ExteriorMark d hd a c s J)
    {A:Set ℂ}(hRay:exactRayMark d hd a c A H):
    exactRayMark d hd a c (pulledPhases d 1 A) J:=by
  let C:=globalChart d hd
  intro u hu
  have hN:‖u‖=1:=hu.1
  have huA:u^d∈A:=by simpa only [pow_one] using hu.2
  have hNu:‖u^d‖=1:=by rw [norm_pow,hN,one_pow]
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let X:ℝ→ℂ:=rayPt (fun p=>globalChi d hd p.1 p.2) a u
  let Y:ℝ→ℂ:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let Z:ℝ→ℂ:=fun t=>J (X t)
  have hEq(t:ℝ)(ht:0<t):criticalIter d c (Z t)=rayPt (fun p=>globalChi d hd p.1 p.2) c (u^d) ((d:ℝ)*t):=by
    rw [show Z t=J (X t) from rfl,hConj,show criticalIter d a (X t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) a (u^d) ((d:ℝ)*t) from map_ray hd C ha hN ht,
      hRay _ huA _ (mul_pos hdR ht)]
  have hZG(t:ℝ)(ht:0<t):greenPotential d c (Z t)=t:=by
    have h:=congrArg (greenPotential d c) (hEq t ht)
    rw [greenPotential_step d hd c,ray_green hd C hc hNu (mul_pos hdR ht)] at h
    exact mul_left_cancel₀ hdR.ne' h
  have hDom(t:ℝ)(ht:0<t):(c,Z t)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c (Z t)
    rw [greenPotential_zero_of_mem hd hc,hZG t ht]
    exact ht
  have hPow(t:ℝ)(ht:0<t):(globalPhi d hd c (Z t))^d=((Real.exp t:ℂ)*u)^d:=by
    rw [←C.conjugacy _ (hDom t ht),hEq t ht,ray_phi hd C hc hNu (mul_pos hdR ht),mul_pow,
      ←ofReal_pow,←Real.exp_nat_mul]
  let k:ℝ→ℂ:=fun t=>globalPhi d hd c (Z t)/((Real.exp t:ℂ)*u)
  have hDen(t:ℝ):((Real.exp t:ℂ)*u)≠0:=
    mul_ne_zero (by exact_mod_cast (Real.exp_pos t).ne')
      (norm_ne_zero_iff.1 (hN.trans_ne one_ne_zero))
  have hkc:ContinuousOn k (Ioi (0:ℝ)):=by
    have hZc:ContinuousOn Z (Ioi (0:ℝ)):=hJ.continuous.comp_continuousOn
      (continuousOn_ray hd C ha hN)
    apply ContinuousOn.div
    · exact C.phi_cont.comp (continuousOn_const.prodMk hZc) (fun t ht=>hDom t ht)
    · fun_prop
    · exact fun t _=>hDen t
  have hkPow(t:ℝ)(ht:0<t):(k t)^d=1:=by
    dsimp [k]
    rw [div_pow,hPow t ht,div_self (pow_ne_zero _ (hDen t))]
  let S:ℝ:=s+1
  have hS:0<S:=by dsimp [S];linarith
  have hSL:s<greenPotential d a (X S):=by
    rw [show greenPotential d a (X S)=S from ray_green hd C ha hN hS]
    dsimp [S]
    linarith
  have hkS:k S=1:=by
    have he:globalPhi d hd c (Z S)=globalPhi d hd a (X S):=(hExt _ hSL).2
    change globalPhi d hd c (Z S)/((Real.exp S:ℂ)*u)=1
    rw [he,show globalPhi d hd a (X S)=(Real.exp S:ℂ)*u from ray_phi hd C ha hN hS,
      div_self (hDen S)]
  let V:={w:ℂ|w^d=1}
  have hV:V.Finite:=by
    have h:=GeneralMultibrot.Levin.finite_preimage_finset (d:=d) (by omega:d>0) (0:ℂ) (finite_singleton (1:ℂ))
    apply h.subset
    intro w hw
    change w^d=1 at hw
    change criticalIter d 0 w=1
    simpa [criticalIter] using hw
  have hM:MapsTo k (Ioi (0:ℝ)) V:=fun t ht=>hkPow t ht
  intro t ht
  have hkt:k t=1:=(isPreconnected_Ioi.constant_of_mapsTo hV.isDiscrete hkc hM ht hS).trans hkS
  have hPhi:globalPhi d hd c (Z t)=(Real.exp t:ℂ)*u:=
    ((div_eq_iff (hDen t)).1 hkt).trans (one_mul _)
  change Z t=Y t
  calc Z t=globalChi d hd c (globalPhi d hd c (Z t)):=(C.chi_phi _ (hDom t ht)).symm
       _=Y t:=by rw [hPhi];rfl

/-- A true homeomorphism with exact positive-ray marking maps the
actual landing points to the corresponding marked landing points. -/
theorem actual_marked_ray_landing_transfer {d:ℕ}(hd:2≤d)
    {a c:ℂ}{A:Set ℂ}{H:ℂ→ℂ}(hH:Continuous H)(hMark:exactRayMark d hd a c A H)
    {u z w:ℂ}(hu:u∈A)
    (hz:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>] 0) (𝓝 z))
    (hw:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 w)):
    H z=w:=by
  have hh:=hH.continuousAt.tendsto.comp hz
  apply tendsto_nhds_unique hh
  exact hw.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hMark u hu t ht).symm)

end GeneralMultibrot.ActualAKLSMarkedRayLift
