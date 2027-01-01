/- Equal actual normalized DH labels give a global QC map which
conjugates the exact central return on an open neighborhood, maps
its characteristic representative and whole fill, and yields the
genuine full cyclic phase germs. This is not yet an original-plane
global polynomial conjugacy. -/
module
public import GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
public import GeneralMultibrot.ActualAKLSCyclePhaseGerms
public import GeneralMultibrot.ActualSatelliteMarkedIntersections
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveDHNormalizedModelUnique
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualSatelliteMarkedIntersections
open GeneralMultibrot.ActualAKLSCyclePhaseGerms
namespace GeneralMultibrot.ActualPrimitiveSameModelCycleGerms
set_option maxHeartbeats 4400000

def trackedOfDisjoint {d p:ℕ}(hd:2≤d){c:ℂ}(R:MarkedReturnData d p c)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
      ((criticalIter d c)^[j] ''littleFill R.L))(hp:0<p):TrackedReturn d hd c p where
  L:=R.L
  hU:=R.component
  hVc:=R.connected
  hVb:=R.bounded
  hVf:=R.full
  hSkip:=R.skip
  h0:=R.zero
  hMarks:=by
    intro i hi hip z hz
    have h:=hDis 0 hp i hip (by omega:0≠i)
    exact (disjoint_left.1 h (by simpa using hz.1) hz.2).elim

theorem actual_equal_marked_model_phase_germs {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c b y v:ℂ}{A:ℝ}(R:MarkedReturnData d p c)(S:MarkedReturnData d p b)
    (hy:y∈criticalIter d c ''littleFill R.L)(hv:v∈criticalIter d b ''littleFill S.L)
    (hRep:1<‖cycleMultiplier d c y p‖)(hRep':1<‖cycleMultiplier d b v p‖)
    (hDis:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
      ((criticalIter d c)^[j] ''littleFill R.L))
    (hDis':∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d b)^[i] ''littleFill S.L)
      ((criticalIter d b)^[j] ''littleFill S.L))
    (M:GlobalMarkedModel (y:=y) hd R A)(N:GlobalMarkedModel (y:=v) hd S A)
    (hMod:M.a=N.a):
    let α:=(criticalIter d c)^[p-1] y
    let β:=(criticalIter d b)^[p-1] v
    ∃H:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic H γ∧H 0=0∧H α=β∧
      H ''littleFill R.L=littleFill S.L∧
      (∃U:Set ℂ,IsOpen U∧littleFill R.L⊆U∧
        ∀z∈U,(criticalIter d b)^[p] (H z)=H ((criticalIter d c)^[p] z))∧
      Nonempty (CyclePhaseGerms hd hp (trackedOfDisjoint hd R hDis hp) (trackedOfDisjoint hd S hDis' hp) H):=by
  dsimp only
  let H:=M.G.trans N.G.symm
  obtain ⟨η,_,hNI⟩:=N.Gqc.inverse_isQCAnalytic'
  have hnH:N.Gqc.1.1.homeomorph (⇑N.G)=N.G:=Homeomorph.ext (fun _=>IsHomeomorph.homeomorph_apply _ _ _)
  have hNQ:IsQCAnalytic N.G.symm η:=by rwa[hnH] at hNI
  obtain ⟨γ,hH⟩:=qc_comp hNQ M.Gqc
  have hHC:IsQCAnalytic H γ:=hH
  have hM0:M.G 0=0:=(M.agreement (M.fillU R.zero)).trans M.J0
  have hN0:N.G 0=0:=(N.agreement (N.fillU S.zero)).trans N.J0
  have hH0:H 0=0:=by change N.G.symm (M.G 0)=0;rw[hM0,←hN0,N.G.symm_apply_apply,hN0]
  have hMG:M.G ''littleFill R.L=filledJuliaSet d M.a:=by
    rw[←M.filled_image];exact image_congr (M.agreement.mono M.fillU)
  have hNG:N.G ''littleFill S.L=filledJuliaSet d N.a:=by
    rw[←N.filled_image];exact image_congr (N.agreement.mono N.fillU)
  have hFill:H ''littleFill R.L=littleFill S.L:=by
    change (N.G.symm∘M.G) ''littleFill R.L=littleFill S.L
    rw[image_comp,hMG,hMod,←hNG,←image_comp]
    have hId:N.G.symm∘N.G=id:=funext (fun _=>N.G.symm_apply_apply _)
    rw[hId,image_id]
  let x:=(criticalIter d c)^[p-1] y
  let z:=(criticalIter d b)^[p-1] v
  have hx:x∈littleFill R.L:=(actual_central_representative_nonzero hd hp R hy hRep).1
  have hz:z∈littleFill S.L:=(actual_central_representative_nonzero hd hp S hv hRep').1
  have hMN:M.J x=N.J z:=by
    have h:=M.mark_landing
    rw[hMod] at h
    exact tendsto_nhds_unique h N.mark_landing
  have hXZ:H x=z:=by
    apply N.G.injective
    change N.G (N.G.symm (M.G x))=N.G z
    rw[N.G.apply_symm_apply,M.agreement (M.fillU hx),N.agreement (N.fillU hz),hMN]
  let f:ℂ→ℂ:=(criticalIter d c)^[p]
  let g:ℂ→ℂ:=(criticalIter d b)^[p]
  let U:=M.V0∩M.U∩f⁻¹' M.U
  let V:=N.V0∩N.U∩g⁻¹' N.U
  have hU:IsOpen U:=(M.V0open.inter M.Uopen).inter (M.Uopen.preimage (return_continuous d c p))
  have hV:IsOpen V:=(N.V0open.inter N.Uopen).inter (N.Uopen.preimage (return_continuous d b p))
  have hKU:littleFill R.L⊆U:=fun x hx=>⟨⟨M.fillV0 hx,M.fillU hx⟩,M.fillU (littleFill_return_invariant R.L hx)⟩
  have hKV:littleFill S.L⊆V:=fun x hx=>⟨⟨N.fillV0 hx,N.fillU hx⟩,N.fillU (littleFill_return_invariant S.L hx)⟩
  have hMConj(x:ℂ)(hx:x∈U):M.G (f x)=criticalIter d M.a (M.G x):=by
    rw[M.agreement hx.2,M.agreement hx.1.2]
    exact M.conjugacy x hx.1.1
  have hNConj(x:ℂ)(hx:x∈V):N.G (g x)=criticalIter d N.a (N.G x):=by
    rw[N.agreement hx.2,N.agreement hx.1.2]
    exact N.conjugacy x hx.1.1
  let O:=U∩H⁻¹' V
  have hO:IsOpen O:=hU.inter (hV.preimage H.continuous)
  have hKO:littleFill R.L⊆O:=by
    intro w hw
    refine ⟨hKU hw,hKV ?_⟩
    rw[←hFill];exact mem_image_of_mem _ hw
  have hConj(w:ℂ)(hw:w∈O):g (H w)=H (f w):=by
    apply N.G.injective
    rw[hNConj _ hw.2]
    have hId(q:ℂ):N.G (H q)=M.G q:=N.G.apply_symm_apply _
    rw[hId,hId,hMConj _ hw.1,hMod]
  exact ⟨H,γ,hHC,hH0,hXZ,hFill,⟨O,hO,hKO,hConj⟩,
    actual_cycle_phase_germs hd hp (trackedOfDisjoint hd R hDis hp) (trackedOfDisjoint hd S hDis' hp)
      hHC hFill hO hKO hConj⟩

end GeneralMultibrot.ActualPrimitiveSameModelCycleGerms
