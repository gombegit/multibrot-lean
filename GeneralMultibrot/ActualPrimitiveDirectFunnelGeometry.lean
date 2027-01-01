/- Uniform Euclidean room of the true analytic collar surrounding the
corrected compact phase. No local connectivity or original trapped
filled-set premise. The normalized correction can therefore be
supported in the actual recovered source. -/
module
public import GeneralMultibrot.ActualPrimitiveEndMarkHeight
public import GeneralMultibrot.ActualPrimitiveExteriorCoreThickness
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.DiamFrontier
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPrimitiveEndMarkHeight
open GeneralMultibrot.ActualPrimitiveExteriorCoreThickness
namespace GeneralMultibrot.ActualPrimitiveDirectFunnelGeometry

def collarRoom (t:ℝ):ℝ:=(8*exteriorGrowth (lowerExteriorLevel t)⁻¹)⁻¹

theorem lower_level_gt_one {t:ℝ}(ht:0<t):1<lowerExteriorLevel t:=by
  unfold lowerExteriorLevel
  exact Real.one_lt_exp_iff.2 (by positivity)

theorem collar_room_pos (t:ℝ):0<collarRoom t:=by
  unfold collarRoom exteriorGrowth
  positivity

/-- An arbitrary true physical collar whose boundary is the marked
horizontal circle has definite Euclidean relative thickness and radius.
Only its analytic interior exterior marking is used. -/
theorem actual_marked_collar_relative_room {K X U:Set ℂ}{φ θ Q:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(A:UniversalEnd X (𝓝ˢ K) θ Q h)
    (hX:X⊆Kᶜ)(hK:IsCompact K)(hd:0<Metric.diam K)
    (hU:IsBounded U)(hKU:K⊆U)
    {t:ℝ}(ht:0<t)(hth:4*t≤h)
    (hFr:frontier U=(fun v:ℝ=>Q ((v:ℂ)+(t:ℂ)*I)) '' Icc 0 1):
    (∀q∈K,∀x∈frontier U,collarRoom t*Metric.diam K≤dist x q)∧
    (∀q∈K,ball q (collarRoom t*Metric.diam K)⊆U)∧
    Metric.diam U≤8*upperExteriorLevel t*Metric.diam K:=by
  have hR:1<lowerExteriorLevel t:=lower_level_gt_one ht
  have hr:0<(lowerExteriorLevel t)⁻¹:=inv_pos.mpr (one_pos.trans hR)
  have hr1:(lowerExteriorLevel t)⁻¹<1:=inv_lt_one_of_one_lt₀ hR
  have hRoom:0<collarRoom t*Metric.diam K:=mul_pos (collar_room_pos t) hd
  have hb:∀q∈K,∀x∈frontier U,collarRoom t*Metric.diam K≤dist x q∧
      dist x q≤4*upperExteriorLevel t*Metric.diam K:=by
    intro q hq x hx
    rw[hFr] at hx
    obtain ⟨v,hv,rfl⟩:=hx
    let w:ℂ:=(v:ℂ)+(t:ℂ)*I
    have hw:w∈S h:=by
      change 0<w.im∧w.im<h
      simp[w,ht]
      linarith
    have hwt:w.im=t:=by simp[w]
    have hQ:Q w∉K:=hX (A.af.maps hw)
    obtain ⟨hLo,hHi⟩:=actual_end_mark_height E A hX ht hth w hw hwt
    have hNorm:‖(θ (Q w))⁻¹‖≤(lowerExteriorLevel t)⁻¹:=by
      rw[norm_inv]
      exact (inv_le_inv₀ ((one_pos.trans hR).trans_le hLo) (one_pos.trans hR)).2 hLo
    have hSep:=actual_exterior_relative_separation E hq hQ hr hr1 hNorm
    refine ⟨?_,actual_exterior_relative_radius E hK hq hQ hd hHi⟩
    simpa[div_eq_mul_inv,collarRoom,mul_comm,w] using hSep
  refine ⟨fun q hq x hx=>(hb q hq x hx).1,?_,?_⟩
  · intro q hq x hx
    by_contra hxU
    obtain ⟨v,hv,hvFr⟩:=(convex_ball q _).isPreconnected.inter_frontier_nonempty
      ⟨q,mem_ball_self hRoom,hKU hq⟩ ⟨x,hx,hxU⟩
    exact (not_lt_of_ge (hb q hq v hvFr).1) (mem_ball.1 hv)
  · have hKn:K.Nonempty:=by
      by_contra! hn
      rw[hn,Metric.diam_empty] at hd
      exact (lt_irrefl _ hd)
    obtain ⟨q,hq⟩:=hKn
    apply (TauCeti.diam_le_diam_frontier hU).trans
    have hUp:0<upperExteriorLevel t:=Real.exp_pos _
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    have hTx:= (hb q hq x hx).2
    have hTy:= (hb q hq y hy).2
    have hTri:=dist_triangle x q y
    rw[dist_comm q y] at hTri
    linarith

theorem actual_scaled_core_correction_inside {A K U C:Set ℂ}{Z:ℂ}{b:ℝ}
    (hZ:Z≠0)(hA:A=(fun z:ℂ=>Z*z) '' K)(h0:(0:ℂ)∈K)(h1:(1:ℂ)∈K)
    (hB:IsBounded A)(hb:0<b)
    (hRoom:∀q∈A,ball q (b*Metric.diam A)⊆U)
    (hC:C⊆(fun z:ℂ=>Z*z) '' {w:ℂ|∃k∈K,dist w k<b}):
    C⊆U:=by
  have ha0:(0:ℂ)∈A:=by rw[hA];exact ⟨0,h0,by simp⟩
  have ha1:Z∈A:=by rw[hA];exact ⟨1,h1,by simp⟩
  have hD:‖Z‖≤Metric.diam A:=by
    simpa using Metric.dist_le_diam_of_mem hB ha1 ha0
  intro x hx
  obtain ⟨w,⟨k,hk,hw⟩,rfl⟩:=hC hx
  have hkA:Z*k∈A:=by rw[hA];exact mem_image_of_mem _ hk
  apply hRoom _ hkA
  rw[mem_ball,dist_eq_norm,←mul_sub,norm_mul,←dist_eq_norm]
  exact (mul_lt_mul_of_pos_left hw (norm_pos_iff.2 hZ)).trans_le
    (by rw[mul_comm ‖Z‖ b];exact mul_le_mul_of_nonneg_left hD hb.le)

end GeneralMultibrot.ActualPrimitiveDirectFunnelGeometry
