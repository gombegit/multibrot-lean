/- Rebase any actual lifted positive-rotation orbit between two
consecutive fixed phases of z↦z^d to the unique canonical
degree-d bin. The arbitrary global turn is accounted for exactly. -/
module
public import GeneralMultibrot.UnboundedSiblingRotationBinArithmetic
public import GeneralMultibrot.UnboundedSiblingCircleTracking
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingRebaseCenterBin
open ActualDynamicalRayOrder ActualCoLandingPeriod
open UnboundedSiblingRotationBinArithmetic
set_option maxHeartbeats 1800000

theorem rebase_center_bin {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {a b:ℝ} (hGap:b=a+1/((d:ℝ)-1))
    (hFix:phaseAngle ((d:ℝ)*a)=phaseAngle a)
    (x:ℕ→ℝ) (hBin:∀ i<q,x i∈Ioo a b)
    (hMono:∀ i j,i<j→j<q→x i<x j)
    (hTurn:∀ i<q,phaseAngle ((d:ℝ)*x i)=phaseAngle (x ((i+1)%q))):
    ∃ j:ℕ,j<d-1 ∧ ∀ i<q,
      phaseAngle (x i)=phaseAngle ((j:ℝ)/((d:ℝ)-1)+(d:ℝ)^i/((d:ℝ)^q-1)) := by
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hFix
  have hdR:0<(d:ℝ)-1:=by exact sub_pos.2 (by exact_mod_cast (show 1<d by omega))
  have ha:a=(m:ℝ)/((d:ℝ)-1):=(eq_div_iff hdR.ne').2 (by nlinarith)
  let D:ℤ:=(d:ℤ)-1
  have hD:0<D:=by dsimp [D];omega
  let j₀:ℤ:=m%D
  let J:=j₀.toNat
  let l:=m/D
  have hJ0:0≤j₀:=Int.emod_nonneg _ hD.ne'
  have hJ1:j₀<D:=Int.emod_lt_of_pos _ hD
  have hJ:J<d-1:=by dsimp [J,D] at *;omega
  have hJZ:(J:ℤ)=j₀:=Int.toNat_of_nonneg hJ0
  have hEq:m=D*l+j₀:=(Int.mul_ediv_add_emod m D).symm
  have hEqR:(m:ℝ)=((d:ℝ)-1)*(l:ℝ)+J:=by
    rw [←hJZ] at hEq
    exact_mod_cast hEq
  have haL:a=(l:ℝ)+(J:ℝ)/((d:ℝ)-1):=by
    rw [ha,hEqR]
    field_simp [hdR.ne']
  let y:ℕ→ℝ:=fun i=>x i-l
  have hY(i:ℕ)(hi:i<q):y i∈Ioo ((J:ℝ)/((d:ℝ)-1)) (((J:ℝ)+1)/((d:ℝ)-1)):=by
    have h:=hBin i hi
    rw [hGap,haL] at h
    have he:((J:ℝ)+1)/((d:ℝ)-1)=(J:ℝ)/((d:ℝ)-1)+1/((d:ℝ)-1):=by ring
    rw [he]
    exact ⟨by dsimp [y];linarith [h.1],by dsimp [y];linarith [h.2]⟩
  have hYturn(i:ℕ)(hi:i<q):phaseAngle ((d:ℝ)*y i)=phaseAngle (y ((i+1)%q)):=by
    have he:(d:ℝ)*y i=(d:ℝ)*x i+((-(d:ℤ)*l:ℤ):ℝ):=by dsimp [y];push_cast;ring
    have he'(n:ℕ):y n=x n+((-l:ℤ):ℝ):=by dsimp [y];push_cast;ring
    rw [he,phaseAngle_add_int,he',phaseAngle_add_int]
    exact hTurn i hi
  have hYmono(i:ℕ)(hi:i+1<q):y i<y (i+1):=by dsimp [y];linarith [hMono i (i+1) (by omega) hi]
  have hClass:=positive_rotation_single_bin hd hq J hJ y hY hYmono hYturn
  refine ⟨J,hJ,?_⟩
  intro i hi
  have he:x i=y i+l:=by dsimp [y];ring
  rw [he,phaseAngle_add_int,hClass i hi]

end GeneralMultibrot.UnboundedSiblingRebaseCenterBin
