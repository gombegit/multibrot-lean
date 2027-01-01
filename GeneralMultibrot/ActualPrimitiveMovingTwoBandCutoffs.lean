/- The exact round cutoffs from one common physical Green gap
produce common physical comparison levels below both source caps,
above both refined first-exit supports, and with d-fold images
above both upper cutoff bands. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedGreenCutoffs
@[expose] public section
noncomputable section
open Complex
open GeneralMultibrot.ActualPrimitiveMarkedGreenCutoffs
namespace GeneralMultibrot.ActualPrimitiveMovingTwoBandCutoffs
set_option autoImplicit false

theorem actual_moving_two_band_cutoffs {d:ℕ}(hd:2≤d)
    {c e:ℝ}(hc:0<c)(he:0<e)(hce:c<(d:ℝ)*e):
    ∃ r a ell t u b S s l v:ℝ,
      1<r∧r<a∧a<ell∧ell<t∧t<u∧u<b∧b<S∧
      t<ell^d∧u^d≤b∧u<Real.exp e∧
      c/(d:ℝ)<s∧s<l∧l<v∧v<e∧
      Real.exp (c/(d:ℝ))<a∧Real.exp s<ell∧Real.exp l=ell∧Real.exp v=u∧c<(d:ℝ)*l:=by
  obtain ⟨r,a,ell,t,u,b,S,hr,hra,hxa,haell,hellt,htu,hub,hbS,hPow,huPow,huE,hcp⟩:=
    actual_marked_green_cutoffs hd he hc hce
  have hell1:1<ell:=hr.trans (hra.trans haell)
  have hell0:0<ell:=zero_lt_one.trans hell1
  have hu0:0<u:=hell0.trans (hellt.trans htu)
  let l:=Real.log ell
  let v:=Real.log u
  have hL:Real.exp l=ell:=Real.exp_log hell0
  have hV:Real.exp v=u:=Real.exp_log hu0
  have hcl:c/(d:ℝ)<l:=by
    apply Real.exp_lt_exp.mp
    rw[hL]
    exact hxa.trans haell
  let s:=(c/(d:ℝ)+l)/2
  have hs:c/(d:ℝ)<s:=by dsimp[s];linarith
  have hsl:s<l:=by dsimp[s];linarith
  have hlv:l<v:=by
    apply Real.exp_lt_exp.mp
    rw[hL,hV]
    exact hellt.trans htu
  have hve:v<e:=by
    apply Real.exp_lt_exp.mp
    rwa[hV]
  have hd0:0<(d:ℝ):=by positivity
  refine ⟨r,a,ell,t,u,b,S,s,l,v,hr,hra,haell,hellt,htu,hub,hbS,hPow,huPow,huE,
    hs,hsl,hlv,hve,hxa,?_,hL,hV,?_⟩
  · rw[←hL]
    exact Real.exp_lt_exp.mpr hsl
  · exact (div_lt_iff₀ hd0).1 hcl |>.trans_eq (mul_comm _ _)
end GeneralMultibrot.ActualPrimitiveMovingTwoBandCutoffs
