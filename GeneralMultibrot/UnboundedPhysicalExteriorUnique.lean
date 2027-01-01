/- The representative of the exterior inverse chart outside the disk
is canonical. Transfer the parent characteristic record from an
existential Full witness to the one fixed actual exterior map. -/
module
public import GeneralMultibrot.UnboundedSiblingLiteralPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open ParamRays (Full Par Wk rayG rayPt cut wake)
open ActualParamRayExterior ActualDynamicalBoettcher ParameterRaysCore
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1200000

theorem actual_external_inverse_unique (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ Ψ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)(hΨ:ExtMap Deg.hd Ψ):
    EqOn Φ Ψ {w:ℂ|1<‖w‖} := by
  intro w hw
  have hΦm:Φ w∈E.chart.source:=by rw [E.source_eq,←hΦ.image];exact ⟨w,hw,rfl⟩
  have hΨm:Ψ w∈E.chart.source:=by rw [E.source_eq,←hΨ.image];exact ⟨w,hw,rfl⟩
  apply E.chart.injOn hΦm hΨm
  rw [hE,hE,hΦ.coord _ hw,hΨ.coord _ hw]

theorem actual_same_external_ray (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ Ψ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)(hΨ:ExtMap Deg.hd Ψ) (x:ℝ)
    {G:ℝ}(hG:0<G):rayG Φ x G=rayG Ψ x G:=by
  apply actual_external_inverse_unique E hE hΦ hΨ
  change 1<‖exp ((G:ℂ)+2*π*I*x)‖
  rw [norm_exp]
  simpa using Real.one_lt_exp_iff.2 hG

theorem actual_same_external_pair (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {X:Full C Λ}{Φ Ψ:ℂ→ℂ}{α β:ℝ}{a:ℂ}
    (hΦ:ExtMap Deg.hd Φ)(hP:Par X Ψ α β)(hW:Wk X Ψ α β a):
    Par X Φ α β∧Wk X Φ α β a:=by
  have hRay(x:ℝ):rayG Φ x =ᶠ[𝓝[>] (0:ℝ)] rayG Ψ x:=by
    filter_upwards [self_mem_nhdsWithin] with G hG
    exact actual_same_external_ray E hE hΦ hP.ext x hG
  have hCut:cut Φ α β (X.Y.ψ 1)=cut Ψ α β (X.Y.ψ 1):=by
    have he(x:ℝ):rayG Φ x '' Ioi 0=rayG Ψ x '' Ioi 0:=
      image_congr (fun G hG=>actual_same_external_ray E hE hΦ hP.ext x hG)
    unfold cut;rw [he,he]
  refine ⟨⟨hΦ,hP.inj,hP.lt,hP.width_lt,hP.per₀,hP.per₁,?_,?_,?_⟩,
    ⟨hW.cont,hW.sub,hW.mem,hW.root,?_⟩⟩
  · exact hP.land₀.congr' (hRay α).symm
  · exact hP.land₁.congr' (hRay β).symm
  · intro x hPer hLand
    exact hP.only x hPer (hLand.congr' (hRay x))
  · intro x hx G hG
    rw [actual_same_external_ray E hE hΦ hP.ext x hG,wake,hCut]
    exact hW.out x hx G hG

end GeneralMultibrot.ActualSibling21
