/- Genuine moving-model annulus conjugacy for the input and its
fixed-reference transported cutoff. The same physical matching
solution M and literal cutoff Φ give the conjugacy; no new moving
class compatibility or independently selected exterior root. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingExteriorCutoffComparison
public import GeneralMultibrot.RigidityGlobalTransfer
public import GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveMovingLabelAnnulusMatch
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_exterior_cross_commutes
    {d:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {z:ℂ}(hz:z∉filledJuliaSet d a):
    cross d hd a b (criticalIter d a z)=criticalIter d b (cross d hd a b z):=by
  have hOut:criticalIter d a z∉filledJuliaSet d a:=fun he=>
    hz (by rw[←preimage_filledJuliaSet hd a];exact he)
  have hCross:=cross_green_inverse hd ha hb z hz
  have hOut':criticalIter d b (cross d hd a b z)∉filledJuliaSet d b:=fun he=>
    hCross.1 (by rw[←preimage_filledJuliaSet hd b];exact he)
  have hDom(c:ℂ)(hc:c∈multibrotSet d)(w:ℂ)(hw:w∉filledJuliaSet d c):(c,w)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c w
    rw[greenPotential_zero_of_mem hd hc]
    exact greenPotential_pos_of_not_mem_filled hd hw
  have hRound:(b,globalPhi d hd a z)∈dynamicalRound d:=by
    change Real.exp (greenPotential d b 0)<‖globalPhi d hd a z‖
    rw[greenPotential_zero_of_mem hd hb,(globalChart d hd).phi_norm _ (hDom a ha z hz),Real.exp_zero]
    rw[←Real.exp_zero];exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hP:globalPhi d hd b (cross d hd a b z)=globalPhi d hd a z:=
    (globalChart d hd).phi_chi _ hRound
  have hEq:= (globalChart d hd).chi_phi (b,criticalIter d b (cross d hd a b z))
    (hDom b hb _ hOut')
  change globalChi d hd b (globalPhi d hd b (criticalIter d b (cross d hd a b z)))=_ at hEq
  rw[(globalChart d hd).conjugacy _ (hDom b hb _ hCross.1),hP] at hEq
  unfold cross
  rw[(globalChart d hd).conjugacy _ (hDom a ha _ hz)]
  exact hEq

theorem actual_moving_label_annulus_match
    {d:ℕ}(hd:2≤d){y a:ℂ}(hy:y∈multibrotSet d)(ha:a∈multibrotSet d)
    {H J Φ:ℂ≃ₜℂ}{L f g q₀ M:ℂ→ℂ}{χ:ℂ→ℝ}
    {A B C s l v:ℝ}(hs:0<s)(hsl:s<l)(hlv:l<v)(hlA:A<l)(hvB:v<B)
    (hlC:C<(d:ℝ)*l)
    (hMatch:∀z,matedGreen d y H z∈Ioo l v→ g (M z)=q₀ z)
    (hBase:∀z,matedGreen d y H z∈Ioo l v→q₀ z=conjugateIter d y H z)
    (hΦ:∀z,Φ z=z+χ z •(M z-z))
    (hPlateau:∀z,matedGreen d y H z∈Icc A B→χ z=1)
    (hHigh:∀z,C≤matedGreen d y H z→χ z=0)
    (hL:∀z,s<greenPotential d a z→L (J z)=Φ (H (cross d hd a y z)))
    {U:Set ℂ}(hConj:∀z,J z∈U→f (J z)=J (criticalIter d a z))
    (hCap:∀z,greenPotential d a z<v→J z∈U):
    ∀z,l<greenPotential d a z→ greenPotential d a z<v→
      L (f (J z))=g (L (J z)):=by
  intro z hzL hzV
  have hzS:s<greenPotential d a z:=hsl.trans hzL
  have hzExt:z∉filledJuliaSet d a:=by
    intro he
    rw[greenPotential_zero_of_mem_filled hd he] at hzS
    exact not_lt_of_ge hs.le hzS
  let x:=cross d hd a y z
  have hX:greenPotential d y x=greenPotential d a z:=
    (cross_green_inverse hd ha hy z hzExt).2.1
  have hPlate:matedGreen d y H (H x)∈Icc A B:=by
    change greenPotential d y (H.symm (H x))∈Icc A B
    rw[H.symm_apply_apply,hX]
    exact ⟨(hlA.trans hzL).le,(hzV.trans hvB).le⟩
  have hInner:matedGreen d y H (H x)∈Ioo l v:=by
    change greenPotential d y (H.symm (H x))∈Ioo l v
    rw[H.symm_apply_apply,hX]
    exact ⟨hzL,hzV⟩
  have hStep:greenPotential d a (criticalIter d a z)>s:=by
    rw[greenPotential_step d hd]
    have hN:1≤(d:ℝ):=by exact_mod_cast (by omega:1≤d)
    have hPos:0≤greenPotential d a z:=(hs.trans hzS).le
    exact hzS.trans_le (le_mul_of_one_le_left hPos hN)
  have hHighX:C≤matedGreen d y H (H (criticalIter d y x)):=by
    change C≤greenPotential d y (H.symm (H (criticalIter d y x)))
    rw[H.symm_apply_apply,greenPotential_step d hd,hX]
    have hd0:0<(d:ℝ):=by positivity
    exact (hlC.trans (mul_lt_mul_of_pos_left hzL hd0)).le
  have hPhiPlate:Φ (H x)=M (H x):=by
    rw[hΦ,hPlateau _ hPlate,one_smul];ring
  have hPhiHigh:Φ (H (criticalIter d y x))=H (criticalIter d y x):=by
    rw[hΦ,hHigh _ hHighX,zero_smul,add_zero]
  rw[hConj z (hCap z hzV),hL _ hStep,hL _ hzS,
    actual_exterior_cross_commutes hd ha hy hzExt]
  change Φ (H (criticalIter d y x))=g (Φ (H x))
  rw[hPhiHigh,hPhiPlate,hMatch _ hInner,hBase _ hInner]
  simp[conjugateIter]

end GeneralMultibrot.ActualPrimitiveMovingLabelAnnulusMatch
