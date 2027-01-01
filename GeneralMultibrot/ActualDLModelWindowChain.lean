/- Actual normalized beta window chain transfers to EVERY original
positive old phase by true marked ray access, with exact material
closure on the whole old compact phase. In particular the physical
before-window contact of each fat petal is a singleton, not an
unproved topological diagram. -/
module
public import GeneralMultibrot.ActualDLPhysicalWindowFromModel
public import GeneralMultibrot.ActualDLGlobalPositivePhaseChart
public import GeneralMultibrot.ActualDLFatPrefixMissedContacts
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLPhysicalWindowFromModel GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLGlobalPositivePhaseChart GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualDLModelWindowChain
set_option maxHeartbeats 2000000

/-- The exact marked context exists for every positive old residue,
from the single chosen actual globally normalized hybrid chart and
actual onto mark relation of the dividing-satellite portrait. -/
theorem actual_physical_mark_context_exists {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:0<q){c a b:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(P:MarkedReturnData d p c)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)(hb:b∈littleFill P.L)
    (hAvoid:∀j:ℕ,0<j→(criticalIter d c)^[j] 0≠b)
    (hAnchor:∀v:ℂ,‖v‖=1→
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>] 0) (𝓝 (J b))→
      ∃u:ℂ,‖u‖=1∧u^(d^(p*q))=u∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 v))
    {α:ℂ}(hα:α≠0)(hSlope:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))(i:Fin p):
    ∃C:Context d p q hd c a,C.P=P∧C.J=J∧C.b=b∧C.i=i:=by
  obtain ⟨H,U,hU,hKU,hEq,hHI,hHL⟩:=actual_global_positive_phase_chart hd hp P J hConj hImg hα hSlope i
  exact ⟨⟨hp,hq,hc,ha,P,J,hJ0,hConj,hImg,b,hb,hAvoid,hAnchor,i,H,U,hU,hKU,hEq,hHI,α,hα,hHL⟩,rfl,rfl,rfl,rfl⟩

/-- Once both material sides of a true marked sector are known,
the closure image is exact since a landed ray pair intersects the
filled set only in its pole. -/
theorem MarkedSector.closed_material {d p q m:ℕ}{hd:2≤d}{c a:ℂ}{C:Context d p q hd c a}
    {Q:RaySector hd a}(P:MarkedSector C m Q):
    C.H ''(C.K∩closure P.S.reg)=filledJuliaSet d a∩closure Q.reg:=by
  have hS:C.K∩closure P.S.reg=(C.K∩P.S.reg)∪{P.S.x}:=by
    ext z;constructor
    · rintro ⟨hz,hcl⟩
      have he:z∈closure P.S.reg∩filledJuliaSet d c:=⟨hcl,C.Kgeom.2 hz⟩
      rw[P.S.closed_filled C.hc] at he
      exact he.elim (fun h=>Or.inl ⟨hz,h.1⟩) Or.inr
    · rintro (hz|hz)
      · exact ⟨hz.1,subset_closure hz.2⟩
      · have he:z=P.S.x:=mem_singleton_iff.1 hz
        rw[he]
        have hh:P.S.x∈closure P.S.reg∩filledJuliaSet d c:=(P.S.closed_filled C.hc).symm ▸ Or.inr (mem_singleton _)
        exact ⟨P.xMem,hh.1⟩
  rw[hS,image_union,P.regEq,image_singleton,P.xImage,inter_comm (filledJuliaSet d a) (closure Q.reg),Q.closed_filled C.ha,inter_comm]

/-- The entire actual nested beta windows, starting with the old
critical gap, transfer with their true orientation. The genuine
next window's left ray is the interior witness (its landing point
distinct from the previous one by exact polynomial return). -/
theorem actual_model_beta_window_chain_transfer {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    (V:ℕ→RaySector hd a){A B:ℝ}(hA:A<0)(hB:0<B)
    (hV0:(V 0).x=C.J C.b)
    (hAL:∀t,(V t).A=A/(d:ℝ)^t)(hBL:∀t,(V t).B=B/(d:ℝ)^t)
    (hStep:∀t,criticalIter d a (V (t+1)).x=(V t).x)
    (hNe:∀t,(V t).x≠(V (t+1)).x):
    ∃W:(t:ℕ)→MarkedSector C t (V t),
      (∀t,C.H ''(C.K∩closure (W t).S.reg)=filledJuliaSet d a∩closure (V t).reg)∧
      ∀t,(W t).S.x≠(W (t+1)).S.x:=by
  classical
  have hReturn:∀t,(criticalIter d a)^[t] (V t).x=C.J C.b:=by
    intro t;induction t with
    | zero=>simpa only[iterate_zero,id_eq] using hV0
    | succ t ih=>rw[iterate_succ_apply,hStep];exact ih
  have hI(t:ℕ):(V (t+1)).A∈Ioo (V t).A (V t).B:=by
    rw[hAL,hAL,hBL,pow_succ,←div_div]
    have hD:0<(d:ℝ):=by positivity
    have hD1:1<(d:ℝ):=by exact_mod_cast (show 1<d from hd)
    have hDt:0<(d:ℝ)^t:=pow_pos hD _
    have hAN:A/(d:ℝ)^t<0:=div_neg_of_neg_of_pos hA hDt
    exact ⟨(lt_div_iff₀ hD).2 (by simpa only[mul_one] using mul_lt_mul_of_neg_left hD1 hAN),
      (div_neg_of_neg_of_pos hAN hD).trans (div_pos hB hDt)⟩
  have hW(t:ℕ):Nonempty (MarkedSector C t (V t)):=by
    obtain ⟨T⟩:=Mark.lift (C:=C) (hReturn (t+1)) (V (t+1)).Al
    exact MarkedSector.lift (hReturn t) (hNe t) (hI t) T
  let W:=fun t=>Classical.choice (hW t)
  exact ⟨W,fun t=>MarkedSector.closed_material (W t),fun t h=>hNe t ((W t).xImage.symm.trans ((congrArg C.H h).trans (W (t+1)).xImage))⟩

end GeneralMultibrot.ActualDLModelWindowChain
