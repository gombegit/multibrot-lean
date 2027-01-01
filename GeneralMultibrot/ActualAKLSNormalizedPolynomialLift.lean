/- The true global critical lift maintains the Böttcher marking
on the entire high exterior, by a single dth-root normalization.
The exterior threshold is divided by d at each lift. -/
module
public import GeneralMultibrot.ActualAKLSPolynomialQCLift
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.DynamicalFullness
public import GeneralMultibrot.ActualAKLSBlaschkeBoundaryLift

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualAKLSPolynomialQCLift GeneralMultibrot.ActualUniformGRTubingQC
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
namespace GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
set_option maxHeartbeats 4000000

def ExteriorMark (d:ℕ)(hd:2≤d)(a c:ℂ)(s:ℝ)(H:ℂ→ℂ):Prop:=
  ∀z:ℂ,s<greenPotential d a z→
    0<greenPotential d c (H z)∧globalPhi d hd c (H z)=globalPhi d hd a z

lemma actual_green_high_preconnected {d:ℕ}(hd:2≤d){a:ℂ}(ha:a∈multibrotSet d)
    {s:ℝ}(hs:0≤s):IsPreconnected {z:ℂ|s<greenPotential d a z}:=by
  let C:=globalChart d hd
  let S:={w:ℂ|Real.exp s<‖w‖}
  have hS:=exterior_preconnected (Real.exp s) (Real.exp_pos s).le
  have hDom(w:ℂ)(hw:w∈S):(a,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d a 0)<‖w‖
    rw [greenPotential_zero_of_mem hd ha]
    exact (Real.exp_le_exp.2 hs).trans_lt hw
  have hCont:ContinuousOn (globalChi d hd a) S:=
    C.chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw=>hDom w hw)
  have hEq:(globalChi d hd a) '' S={z:ℂ|s<greenPotential d a z}:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hD:=C.chi_maps (a,w) (hDom w hw)
      have hP:=C.phi_norm _ hD
      rw [C.phi_chi _ (hDom w hw)] at hP
      exact Real.exp_lt_exp.1 (hP ▸ hw)
    · intro hz
      have hD:(a,z)∈dynamicalDomain d:=by
        change greenPotential d a 0<greenPotential d a z
        rw [greenPotential_zero_of_mem hd ha]
        exact hs.trans_lt hz
      refine ⟨globalPhi d hd a z,?_,C.chi_phi _ hD⟩
      change Real.exp s<‖globalPhi d hd a z‖
      rw [C.phi_norm _ hD]
      exact Real.exp_lt_exp.2 hz
  rw [←hEq]
  exact hS.image _ hCont

theorem actual_normalized_polynomial_QC_lift {d:ℕ}(hd:2≤d)
    {a c:ℂ}(ha:a∈multibrotSet d)(hc:c∈multibrotSet d)
    {s:ℝ}(hs:0<s){H:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H b)(hValue:H a=c)
    (hExt:ExteriorMark d hd a c s H):
    ∃J:ℂ→ℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic J bJ∧bJ.K≤b.K∧J 0=0∧
      (∀z:ℂ,criticalIter d c (J z)=H (criticalIter d a z))∧
      ExteriorMark d hd a c (s/(d:ℝ)) J:=by
  let C:=globalChart d hd
  obtain ⟨J,bJ,hJ,hJK,hJ0,hEq,hEquiv⟩:=actual_polynomial_QC_lift hd hH hValue
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  let t:=s/(d:ℝ)
  have ht:0<t:=div_pos hs hdR
  let S:={z:ℂ|t<greenPotential d a z}
  have hSource(z:ℂ)(hz:z∈S):(a,z)∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a z
    rw [greenPotential_zero_of_mem hd ha]
    exact ht.trans hz
  have hHigh(z:ℂ)(hz:z∈S):s<greenPotential d a (criticalIter d a z):=by
    rw [greenPotential_step d hd a z]
    exact (by simpa [t,mul_comm] using (div_lt_iff₀ hdR).1 hz)
  have hJE(z:ℂ)(hz:z∈S):0<greenPotential d c (J z)∧
      (globalPhi d hd c (J z))^d=(globalPhi d hd a z)^d:=by
    have h:=hExt _ (hHigh z hz)
    have hG:=h.1
    rw [←hEq,greenPotential_step d hd c] at hG
    have hPos:0<greenPotential d c (J z):=pos_of_mul_pos_right hG hdR.le
    have hD:(c,J z)∈dynamicalDomain d:=by
      change greenPotential d c 0<greenPotential d c (J z)
      rw [greenPotential_zero_of_mem hd hc]
      exact hPos
    refine ⟨hPos,?_⟩
    rw [←C.conjugacy _ hD,←C.conjugacy _ (hSource z hz),hEq z]
    exact h.2
  have hZG(z:ℂ)(hz:z∈S):z≠0:=fun he=>by
    subst z
    change t<greenPotential d a 0 at hz
    rw [greenPotential_zero_of_mem hd ha] at hz
    exact ht.not_gt hz
  obtain ⟨z₀,hz₀⟩:=greenSuperlevel_nonempty hd a t
  have hzD:=hSource z₀ hz₀
  let w₀:=globalPhi d hd a z₀
  have hw₀:(c,w₀)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖globalPhi d hd a z₀‖
    rw [C.phi_norm _ hzD,greenPotential_zero_of_mem hd hc]
    exact Real.exp_lt_exp.2 (ht.trans hz₀)
  let y₀:=globalChi d hd c w₀
  have hyD:=C.chi_maps _ hw₀
  have hyΦ:globalPhi d hd c y₀=w₀:=C.phi_chi _ hw₀
  have hjD:(c,J z₀)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c (J z₀)
    rw [greenPotential_zero_of_mem hd hc]
    exact (hJE z₀ hz₀).1
  have hFtarget(z:ℂ)(hz:(c,z)∈dynamicalDomain d):(c,criticalIter d c z)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c z at hz
    change greenPotential d c 0<greenPotential d c (criticalIter d c z)
    rw [greenPotential_zero_of_mem hd hc] at hz ⊢
    rw [greenPotential_step d hd c]
    exact mul_pos hdR hz
  have hFy:criticalIter d c y₀=criticalIter d c (J z₀):=by
    have he:globalPhi d hd c (criticalIter d c y₀)=globalPhi d hd c (criticalIter d c (J z₀)):=by
      rw [C.conjugacy _ hyD,C.conjugacy _ hjD,hyΦ,(hJE z₀ hz₀).2]
    calc criticalIter d c y₀=globalChi d hd c (globalPhi d hd c (criticalIter d c y₀)):=
          (C.chi_phi _ (hFtarget y₀ hyD)).symm
         _=globalChi d hd c (globalPhi d hd c (criticalIter d c (J z₀))):=
          congrArg (globalChi d hd c) he
         _=_:=C.chi_phi _ (hFtarget (J z₀) hjD)
  obtain ⟨z',hz'⟩:=hJ.1.1.surjective y₀
  have hzPow:z'^d=z₀^d:=by
    have he:H (criticalIter d a z')=H (criticalIter d a z₀):=by
      rw [←hEq,←hEq,hz',hFy]
    exact add_right_cancel (hH.1.1.injective he)
  let ζ:=z'/z₀
  have hζ:ζ^d=1:=by dsimp [ζ];rw [div_pow,hzPow,div_self (pow_ne_zero _ (hZG z₀ hz₀))]
  have hζ0:ζ≠0:=fun he=>by rw [he,zero_pow (by omega:d≠0)] at hζ;exact zero_ne_one hζ
  let L:ℂ→ℂ:=fun z=>J (ζ*z)
  obtain ⟨bR,hR,hRK⟩:=actual_affine_QC_one hζ0 0
  obtain ⟨bL,hL,hLK⟩:=actual_qc_comp_bound hJ hR
  have hL':NoWanderingDomains.IsQCAnalytic L bL:=by simpa [L,Function.comp_def] using hL
  have hLK':bL.K≤b.K:=by
    calc
      _ ≤ bJ.K*bR.K:=hLK
      _ ≤ bJ.K*1:=mul_le_mul_of_nonneg_left hRK (by linarith [bJ.one_le_K])
      _ ≤ b.K:=by simpa only [mul_one] using hJK
  have hL0:L 0=0:=by simp [L,hJ0]
  have hLE(z:ℂ):criticalIter d c (L z)=H (criticalIter d a z):=by
    change criticalIter d c (J (ζ*z))=H (criticalIter d a z)
    rw [hEq]
    simp [criticalIter,mul_pow,hζ]
  have hLs(z:ℂ)(hz:z∈S):ζ*z∈S:=by
    have he:greenPotential d a (ζ*z)=greenPotential d a z:=by
      have h:=greenPotential_step d hd a (ζ*z)
      rw [show criticalIter d a (ζ*z)=criticalIter d a z by simp [criticalIter,mul_pow,hζ],
        greenPotential_step d hd a] at h
      exact (mul_left_cancel₀ hdR.ne' h).symm
    exact (by change t<greenPotential d a (ζ*z);rwa [he])
  have hLD(z:ℂ)(hz:z∈S):(c,L z)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c (L z)
    rw [greenPotential_zero_of_mem hd hc]
    exact (hJE (ζ*z) (hLs z hz)).1
  have hPow(z:ℂ)(hz:z∈S):(globalPhi d hd c (L z))^d=(globalPhi d hd a z)^d:=by
    rw [←C.conjugacy _ (hLD z hz),←C.conjugacy _ (hSource z hz),hLE z]
    exact (hExt _ (hHigh z hz)).2
  have hLz:L z₀=y₀:=by
    change J (ζ*z₀)=y₀
    rw [show ζ*z₀=z' from div_mul_cancel₀ _ (hZG z₀ hz₀),hz']
  let k:ℂ→ℂ:=fun z=>globalPhi d hd c (L z)/globalPhi d hd a z
  have hNe(z:ℂ)(hz:z∈S):globalPhi d hd a z≠0:=norm_ne_zero_iff.1 (by
    rw [C.phi_norm _ (hSource z hz)]
    exact (Real.exp_pos _).ne')
  have hkc:ContinuousOn k S:=by
    apply ContinuousOn.div
    · exact C.phi_cont.comp ((continuous_const.prodMk hL'.1.1.continuous).continuousOn) (fun z hz=>hLD z hz)
    · exact C.phi_cont.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun z hz=>hSource z hz)
    · exact hNe
  let Z:={w:ℂ|w^d=1}
  have hZ:Z.Finite:=by
    have hFin:=GeneralMultibrot.Levin.finite_preimage_finset (d:=d) (by omega:d>0) (0:ℂ) (finite_singleton (1:ℂ))
    apply hFin.subset
    intro z hz
    change criticalIter d 0 z=1
    change z^d=1 at hz
    simpa [criticalIter] using hz
  have hkM:MapsTo k S Z:=by
    intro z hz
    change (globalPhi d hd c (L z)/globalPhi d hd a z)^d=1
    rw [div_pow,hPow z hz,div_self (pow_ne_zero _ (hNe z hz))]
  have hk0:k z₀=1:=by
    dsimp [k]
    rw [hLz,hyΦ,show w₀=globalPhi d hd a z₀ from rfl,div_self (hNe z₀ hz₀)]
  have hSc:IsPreconnected S:=actual_green_high_preconnected hd ha ht.le
  refine ⟨L,bL,hL',hLK',hL0,hLE,?_⟩
  intro z hz
  have hzS:z∈S:=hz
  have hK:k z=1:=(hSc.constant_of_mapsTo hZ.isDiscrete hkc hkM hzS hz₀).trans hk0
  exact ⟨(hJE (ζ*z) (hLs z hzS)).1,
    (div_eq_iff (hNe z hzS)).1 hK |>.trans (one_mul _)⟩

end GeneralMultibrot.ActualAKLSNormalizedPolynomialLift
