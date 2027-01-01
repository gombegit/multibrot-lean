/- Local marked-ray lift through an actual finite graph motion.
The conjugacy is used only on the specified actual ray, never
elsewhere in the dynamical plane. Based on the checked baseline
ActualAKLSMarkedRayLift. -/
module
public import GeneralMultibrot.ActualAKLSMarkedRayLift
public import GeneralMultibrot.ActualMultiStarPulledMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualMultiStarPulledMotion GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_local_ray_lift_preserves_pulled_rays {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {H J:ℂ→ℂ}(hJ:IsHomeomorph J)
    
    {s:ℝ}(hs:0<s)(hExt:ExteriorMark d hd a c s J)
    {A:Set ℂ}(hRay:exactRayMark d hd a c A H)
    (hConj:∀u∈pulledPhases d 1 A,∀t>0,
      criticalIter d c (J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))=
      H (criticalIter d a (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))):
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
    rw [show Z t=J (X t) from rfl,show criticalIter d c (J (X t))=H (criticalIter d a (X t)) from hConj u hu t ht,show criticalIter d a (X t)=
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


/-- All actual finite pulled-ray labels at once, for one fixed
genuine physical graph motion. The only conjugacy needed is on
the largest actual finite completed-ray set. -/
theorem actual_finite_graph_motion_exact_rays {d N:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A:Set ℂ}(hF:MapsTo (fun u:ℂ=>u^d) A A)
    {H:ℂ→ℂ}(hH:IsHomeomorph H){R:ℝ}(hR:0<R)
    (hExt:ExteriorMark d hd a b R H)
    (hBase:exactRayMark d hd a b A H)
    (hConj:∀z∈completeRaySet hd a (pulledPhases d N A),
      criticalIter d b (H z)=H (criticalIter d a z)):
    ∀j≤N,exactRayMark d hd a b (pulledPhases d j A) H:=by
  have he(j:ℕ):pulledPhases d 1 (pulledPhases d j A)=pulledPhases d (j+1) A:=by
    ext u
    constructor
    · intro h
      refine ⟨h.1,?_⟩
      change u^(d^(j+1))∈A
      rw[show d^(j+1)=d*d^j by rw[pow_succ,Nat.mul_comm],pow_mul]
      simpa only[pow_one] using h.2.2
    · intro h
      refine ⟨h.1,?_,?_⟩
      · rw[pow_one,norm_pow,h.1,one_pow]
      · change (u^(d^1))^(d^j)∈A
        rw[pow_one,←pow_mul,show d*d^j=d^(j+1) by rw[pow_succ,Nat.mul_comm]]
        exact h.2
  intro j
  induction j with
  | zero=>
    intro _ u hu t ht
    exact hBase u (by simpa[pulledPhases] using hu.2) t ht
  | succ j ih=>
    intro hj
    rw[←he j]
    apply actual_local_ray_lift_preserves_pulled_rays hd ha hb hH hR hExt (ih (by omega))
    intro u hu t ht
    apply hConj
    rw[he j] at hu
    exact ⟨u,pulledPhases_mono_depth d hF hj hu,Or.inl ⟨t,ht,rfl⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
