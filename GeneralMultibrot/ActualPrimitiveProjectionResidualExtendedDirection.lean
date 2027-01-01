/- Actual middle projection residuals, not arbitrary target
Banach directions, extend holomorphically past their output cap.
The exact moving model return is the extension, obtained from the
existing full positive Green return and strict outer containment.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCapStrictExtension
public import GeneralMultibrot.ActualPrimitiveProjectionFullCapReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveProjectionFullCapReturn
open GeneralMultibrot.ActualPrimitiveMatedCapStrictExtension
open GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
namespace GeneralMultibrot.ActualPrimitiveProjectionResidualExtendedDirection
set_option autoImplicit false
set_option maxHeartbeats 420000

theorem actual_projection_residual_extended_direction
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d){H:ℂ≃ₜℂ}(hH0:H 0=0)
    {E:ℝ}(hE:0<E){q₀:Tan d (cap d y H E)}
    (hBase:EqOn (fn q₀) (conjugateIter d y H) (cap d y H E))
    {a' a h b c e:ℝ}(ha':0<a')(haa:a'<a)(hah:a<h)
    (hhb:h<b)(hbc:b<c)(hcE:c<E)(had:a<c/(d:ℝ))
    (hce:c/(d:ℝ)<e)(heh:e<h)
    {χ:ℂ→ℝ}(hPlateau:∀z,matedGreen d y H z∈Icc a b→χ z=1)
    (hHigh:∀z,c≤matedGreen d y H z→χ z=0)
    (P:Projection d y H (cap d y H E) q₀ a' a h b c e χ)
    {X:Set ℂ}(hX:Bornology.IsBounded X)(hVX:cap d y H e⊆X):
    ∀q∈ball q₀ P.ε,
      tanRestrict P.sub q-P.proj q∈closure (range (tanRestrict (d:=d) hVX)):=by
  intro q hq
  have hdC:0<(d:ℝ):=by positivity
  have he:0<e:=(div_pos (ha'.trans (haa.trans (hah.trans (hhb.trans hbc)))) hdC).trans hce
  have heE:e<E:=heh.trans (hhb.trans (hbc.trans hcE))
  let U:=cap d y H E
  let V:=cap d y H e
  let J:=P.J q
  let G:=conjugateIter d y J
  let O:=J '' {z:ℂ|greenPotential d y z<h}
  have hUo:IsOpen U:=(actual_mated_open_cap hd hy H hE).1
  have hg:Continuous (greenPotential d y):=by
    have pair:=(show Continuous (fun _ : ℂ => y) from continuous_const).prodMk (show Continuous (@id ℂ) from continuous_id)
    have hg:=(continuous_greenPotential d hd).comp pair
    exact hg
  have hO:IsOpen O:=J.isOpenMap _ (isOpen_lt hg continuous_const)
  have hCore:closure V⊆O:=(P.outer q hq).trans (image_mono (fun z hz=>
    lt_trans hz (show (e+h)/2<h by linarith)))
  have hG:DifferentiableOn ℂ G O:=actual_projection_full_cap_return hd hy hUo hBase
    ha' haa hah hhb hbc hcE had hce heh (fun _ hz=>hz) hPlateau hHigh P hq
  obtain ⟨t,het,htE,htO⟩:=actual_mated_cap_strict_extension hd hy H he heE hO hCore
  let F:ℂ→ℂ:=fun z=>fn q z-G z
  have hF:DifferentiableOn ℂ F (cap d y H t):=
    ((fn_diff q).1.mono (fun z hz=>(show matedGreen d y H z < t from hz).trans htE)).sub
      (hG.mono (subset_closure.trans htO))
  let v:=tanRestrict P.sub q-P.proj q
  have hEq:∀z:closure V,v.1 z=F z:=by
    intro z
    change (tanRestrict P.sub q).1 z-(P.proj q).1 z=fn q z-G z
    rw[show G z=fn (P.proj q) z from (P.ret q hq z z.2).symm,
      ←fn_tanRestrict_eq P.sub q z.2,fn_of _ z.2,fn_of _ z.2]
    ring
  exact actual_mated_cap_extended_direction hd hy H hH0 he het hX hVX v hF hEq

end GeneralMultibrot.ActualPrimitiveProjectionResidualExtendedDirection
