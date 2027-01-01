/- Actual same canonical whole rectangle width through a real QR
covering strip equivalence. The source/target rectangular changes
are conformal, so the real finite covering distortion factor occurs
once. The map is injective because it is the same true universal
strip homeomorphism, not an arbitrary noninjective QR immersion. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectedRectangleEnds
public import GeneralMultibrot.ActualPrimitiveQRRectangleWidth
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ActualPrimitiveProjectedRectangleEnds GeneralMultibrot.ActualPrimitiveQRRectangleWidth
namespace GeneralMultibrot.ActualPrimitiveProjectedQRArcWidth
set_option maxHeartbeats 3500000
def AbsQR (κ:ℝ)(A:ℂ→L[ℝ]ℂ):Prop:=‖A‖^2≤κ*|A.det|
theorem absQR_comp {κ κ':ℝ}{A B:ℂ→L[ℝ]ℂ}(hκ:0≤κ)(hκ':0≤κ')
    (hA:AbsQR κ A)(hB:AbsQR κ' B):AbsQR (κ*κ') (A.comp B):=by
  unfold AbsQR at *
  have hDet:(A.comp B).det=A.det*B.det:=by
    simp [ContinuousLinearMap.det,ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
  calc
    ‖A.comp B‖^2≤(‖A‖*‖B‖)^2:=by gcongr;exact A.opNorm_comp_le B
    _=‖A‖^2*‖B‖^2:=by ring
    _≤(κ*|A.det|)*(κ'*|B.det|):=mul_le_mul hA hB (by positivity) (by positivity)
    _=_:=by rw [hDet,abs_mul];ring
theorem actual_conformal_absQR {g:ℂ→ℂ}{z:ℂ}(hd:DifferentiableAt ℂ g z):
    AbsQR 1 (fderiv ℝ g z):=by
  let A:ℂ→L[ℝ]ℂ:=(ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have he:HasFDerivAt g A z:=hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hA(v:ℂ):A v=deriv g z*v:=by simp [A,mul_comm]
  have hn:‖A‖≤‖deriv g z‖:=A.opNorm_le_bound (norm_nonneg _) fun v=>by rw [hA,norm_mul]
  unfold AbsQR
  rw [he.fderiv]
  change ‖A‖^2≤1*|A.det|
  rw [one_mul,show |A.det|=‖deriv g z‖^2 from GeneralMultibrot.CanonicalIdeal.det_smulRight _]
  gcongr
variable {ι η:Type}{Y Z:Set ℂ}{N:ι→Filter ℂ}{M:η→Filter ℂ}
variable {P:ι→ℂ→ℂ}{Q:η→ℂ→ℂ}{h:ι→ℝ}{k:η→ℝ}
variable (H:Sys Y N P h)(K:Sys Z M Q k)(a:Arc P h)(b:Arc Q k)
variable (A:Rec a)(B:Rec b)(T U:ℂ→ℂ)
variable (Tm:MapsTo T (S (h a.e)) (S (k b.e)))
variable (Um:MapsTo U (S (h a.f)) (S (k b.f)))
variable (hSquare:∀z∈S (h a.e),b.T (T z)=U (a.T z))
variable (Tlow:∀η>0,∃δ>0,∀z∈S (h a.e),z.im<δ→(T z).im<η)
variable (Ulow:∀η>0,∃δ>0,∀z∈S (h a.f),z.im<δ→(U z).im<η)
variable {κ:ℝ}(hκ:0≤κ)(hT:ContDiffOn ℝ 1 T (S (h a.e)))
variable (hTi:InjOn T (S (h a.e)))(hQR:∀z∈S (h a.e),AbsQR κ (fderiv ℝ T z))
include H K A B Tm Um hSquare Tlow Ulow hκ hT hTi hQR in
theorem actual_projected_QR_arc_width:a.wid≤κ*b.wid:=by
  let G:=rectangleMap a b A B T
  have hAc:ContDiffOn ℝ 1 A.Φ (Bx A.W):=
    ((A.q.d.analyticOnNhd (isOpen_Bx _)).restrictScalars).contDiffOn_of_completeSpace
  have hBc:ContDiffOn ℝ 1 B.Ψ (S (k b.e)):=
    ((B.q.d'.analyticOnNhd (isOpen_S _)).restrictScalars).contDiffOn_of_completeSpace
  have hG:ContDiffOn ℝ 1 G (Bx A.W):=hBc.comp (hT.comp hAc A.q.m) (Tm.comp A.q.m)
  have hGi:InjOn G (Bx A.W):=by
    intro z hz w hw he
    have hP:T (A.Φ z)=T (A.Φ w):=by
      have hEq:=congrArg B.Φ he
      change B.Φ (B.Ψ (T (A.Φ z)))=B.Φ (B.Ψ (T (A.Φ w))) at hEq
      simpa only[B.q.r _ (Tm (A.q.m hz)),B.q.r _ (Tm (A.q.m hw))] using hEq
    have hEq:=congrArg A.Ψ (hTi (A.q.m hz) (A.q.m hw) hP)
    simpa only[A.q.l _ hz,A.q.l _ hw] using hEq
  have hGD:∀z∈Bx A.W,AbsQR κ (fderiv ℝ G z):=by
    intro z hz
    let u:=A.Φ z
    let w:=T u
    have hu:u∈S (h a.e):=A.q.m hz
    have hw:w∈S (k b.e):=Tm hu
    have AD:=A.q.d.differentiableAt ((isOpen_Bx _).mem_nhds hz)
    have BD:=B.q.d'.differentiableAt ((isOpen_S _).mem_nhds hw)
    have TD:=hT.differentiableOn (by norm_num) |>.differentiableAt ((isOpen_S _).mem_nhds hu)
    have h1:=AD.restrictScalars (𝕜:=ℝ) |>.hasFDerivAt
    have h2:=TD.hasFDerivAt
    have h3:=BD.restrictScalars (𝕜:=ℝ) |>.hasFDerivAt
    have hEq:fderiv ℝ G z=(fderiv ℝ B.Ψ w).comp ((fderiv ℝ T u).comp (fderiv ℝ A.Φ z)):=
      (h3.comp z (h2.comp z h1)).fderiv
    rw [hEq]
    simpa only [one_mul,mul_one] using absQR_comp zero_le_one (mul_nonneg hκ zero_le_one)
      (actual_conformal_absQR BD) (absQR_comp hκ zero_le_one (hQR u hu) (actual_conformal_absQR AD))
  rw [A.wid,B.wid]
  exact actual_QR_rectangle_width A.q.pos B.q.pos hκ hG hGi (rectangleMap_maps a b A B T Tm) hGD
    (actual_project_rectangle_bottom K a b A B T Tm Tlow)
    (actual_project_rectangle_top H K a b A B T U Tm Um hSquare Ulow)
end GeneralMultibrot.ActualPrimitiveProjectedQRArcWidth
#print axioms GeneralMultibrot.ActualPrimitiveProjectedQRArcWidth.actual_projected_QR_arc_width
