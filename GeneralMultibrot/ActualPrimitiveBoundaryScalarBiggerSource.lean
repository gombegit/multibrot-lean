/- Enlargement of the common operating Banach source is literal
restriction of the same physical polynomial. No new hybrid chart,
canonical scalar, or zero-set assumption is made. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
public import GeneralMultibrot.ActualPrimitiveMarkedCrossChartCommon
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveBoundaryScalarWithCore
open GeneralMultibrot.ActualPrimitiveMarkedCrossChartCommon
namespace GeneralMultibrot.ActualPrimitiveBoundaryScalarBiggerSource
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_boundary_base_projection_transport
    {d:ℕ}{y:ℂ}{H:ℂ≃ₜℂ}{V:Set ℂ}{p q:Tan d V}
    (hp:p=q){a' a h b c e:ℝ}{χ:ℂ→ℝ}
    (P:Projection d y H V p a' a h b c e χ):
    (hp ▸ P:Projection d y H V q a' a h b c e χ).proj=P.proj:=by subst q;rfl

def boundary_scalar_bigger_source
    {d:ℕ}{y:ℂ}{X V:Set ℂ}(hVX:V⊆X)
    {q₀:Tan d X}(S:BoundaryScalar d y V (tanRestrict hVX q₀)):
    BoundaryScalar d y X q₀:=by
  let hSub:=S.sub.trans hVX
  have hq:tanRestrict S.sub (tanRestrict hVX q₀)=tanRestrict hSub q₀:=by
    apply Subtype.ext
    ext z
    rfl
  let P:Projection d y S.H (cap d y S.H S.s) (tanRestrict hSub q₀)
    S.a' S.a S.h S.b S.c S.e S.χ:=hq ▸ S.P
  have hProj:P.proj=S.P.proj:=actual_boundary_base_projection_transport hq S.P
  have hPsub:P.sub=S.P.sub:=Subsingleton.elim _ _
  refine {
    H:=S.H,β:=S.β,qc:=S.qc,zero:=S.zero,ae:=S.ae,
    O:=S.O,Oopen:=S.Oopen,Osub:=S.Osub.trans hVX,core:=S.core,
    conj:=?_,s:=S.s,e:=S.e,a':=S.a',a:=S.a,h:=S.h,b:=S.b,c:=S.c,
    epos:=S.epos,χ:=S.χ,sub:=hSub,P:=P,Ψ:=S.Ψ,
    ana:=hq ▸ S.ana,atZero:=hq ▸ S.atZero,transv:=?_,fixed:=?_}
  · intro z hz
    rw[←fn_tanRestrict_eq hVX q₀ (subset_closure (S.Osub hz))]
    exact S.conj hz
  · intro Z hZ hSZ
    rw[←hq]
    exact S.transv hZ hSZ
  · rw[hProj,hPsub,←hq]
    exact S.fixed

theorem boundary_scalar_bigger_source_eval
    {d:ℕ}{y:ℂ}{X V:Set ℂ}(hVX:V⊆X)
    {q₀:Tan d X}(S:BoundaryScalar d y V (tanRestrict hVX q₀))(q:Tan d X):
    (boundary_scalar_bigger_source hVX S).eval q=S.eval (tanRestrict hVX q):=by
  rfl

theorem actual_boundary_scalar_different_source_order
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈frontier (multibrotSet d))
    {X U V:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hXb:Bornology.IsBounded X)
    (hUX:U⊆X)(hVX:V⊆X)
    {c:ℂ}{q:ℂ→Tan d X}(hq:AnalyticAt ℂ q c)
    (S:BoundaryScalar d y U (tanRestrict hUX (q c)))
    (T:BoundaryScalar d y V (tanRestrict hVX (q c)))
    (hCore:S.H ''filledJuliaSet d y=T.H ''filledJuliaSet d y):
    analyticOrderNatAt (fun z=>T.eval (tanRestrict hVX (q z))) c=
      analyticOrderNatAt (fun z=>S.eval (tanRestrict hUX (q z))) c:=by
  have h:=actual_boundary_scalar_same_core_order hd hy hX hX0 hXb hq
    (boundary_scalar_bigger_source hUX S) (boundary_scalar_bigger_source hVX T) hCore
  have hS:(boundary_scalar_bigger_source hUX S).eval∘q=
      fun z=>S.eval (tanRestrict hUX (q z)):=funext fun z=>boundary_scalar_bigger_source_eval hUX S (q z)
  have hT:(boundary_scalar_bigger_source hVX T).eval∘q=
      fun z=>T.eval (tanRestrict hVX (q z)):=funext fun z=>boundary_scalar_bigger_source_eval hVX T (q z)
  rwa[hS,hT] at h
end GeneralMultibrot.ActualPrimitiveBoundaryScalarBiggerSource
