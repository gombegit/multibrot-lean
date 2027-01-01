/- Every genuine copy corridor chart admits a finite Taylor-jet
barrier. The scaled jet error is large on its true OO frontier.
This barrier can be fixed before taking any physical sample. -/
module
public import GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
public import GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
public import GeneralMultibrot.ActualPrimitiveCopyOOFrontierJetBarrier
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical BigOperators
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCommonCopyCorridorFrameAtlas
open GeneralMultibrot.ActualPrimitiveCopyOOFrontierJetBarrier
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry (coeffScale)
namespace GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
set_option maxHeartbeats 4500000

structure JetChart (d:ℕ)(hd:2≤d) extends CopyCorridorRoomChart d hd where
  jetCount:ℕ
  jetBarrier:∀(n:ℕ)(hn:3≤n+1)(σ a c:ℂ),
    Nonempty (PrimitiveCopyMember (p:=n+1) hd a)→
    c∈frontier (model.openClass d (n+1) (coeffScale d n σ) cap Up a)→
    ∃k<jetCount+1,1/((jetCount:ℝ)+1)≤
      ‖iteratedDeriv k (actualReturn d n σ c) 0-iteratedDeriv k G 0‖

theorem actual_jet_frame_holomorphic {d:ℕ}(hd:2≤d){G:ℂ→ℂ}(F:Frame d G):
    DifferentiableOn ℂ G F.U:=by
  have hP:MapsTo (fun z:ℂ=>F.ω*(F.source.ψ z)^d) F.U (ball (0:ℂ) 1):=by
    intro z hz
    rw[mem_ball_zero_iff,norm_mul,F.phase,one_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (F.source.ψb.mapsTo hz)) (by omega:d≠0)
  have hD:DifferentiableOn ℂ (F.target.φ ∘ (fun z:ℂ=>F.ω*(F.source.ψ z)^d)) F.U:=
    F.target.φd.comp ((F.source.ψd.pow d).const_mul F.ω) hP
  apply hD.congr
  intro z hz
  change G z=F.target.φ (F.ω*(F.source.ψ z)^d)
  rw[←F.power _ (F.source.ψb.mapsTo hz),F.source.left z hz]

theorem actual_copy_corridor_chart_with_jet_barrier {d:ℕ}(hd:2≤d)
    (X:CopyCorridorRoomChart d hd):
    ∃Y:JetChart d hd,Y.toCopyCorridorRoomChart=X:=by
  let Jz:ℂ≃ₜℂ:=(Homeomorph.mulLeft₀ (X.G 0) X.scale).trans X.J
  have hJz0:Jz 0=0:=by change X.J (X.G 0*0)=0;rw[mul_zero,X.zero]
  have hJz:Jz ''X.K=filledJuliaSet d X.a:=by
    change (X.J∘(fun z:ℂ=>X.G 0*z)) ''X.K=_
    rw[Set.image_comp,X.scaled,X.map]
  have hConjz:∀z∈X.K,Jz (X.G (X.G 0*z)/(X.G 0))=criticalIter d X.a (Jz z):=by
    intro z hz
    change X.J (X.G 0*(X.G (X.G 0*z)/X.G 0))=criticalIter d X.a (X.J (X.G 0*z))
    rw[show X.G 0*(X.G (X.G 0*z)/X.G 0)=X.G (X.G 0*z) by field_simp [X.scale]]
    apply X.conj
    apply X.core
    rw[←X.scaled]
    exact mem_image_of_mem _ hz
  have hG:DifferentiableOn ℂ X.G X.Up:=
    (actual_jet_frame_holomorphic hd X.frame).mono
      (subset_closure.trans (X.Upsub.trans (X.Nsub.trans X.sub)))
  obtain ⟨m,hm⟩:=actual_copy_model_chart_uniform_frontier_jet_barrier hd X.compact X.connected X.Kzero X.room X.scale X.model
    X.Upopen X.Upconn X.Upcompact X.Wsub hG X.fitUp X.fitQ X.fitW X.capRoom hJz0 hJz hConjz
  exact ⟨⟨X,m,hm⟩,rfl⟩

def jetScale {d:ℕ}{hd:2≤d}(X:JetChart d hd):ℝ:=2*((X.jetCount:ℝ)+1)

def jetError {d:ℕ}{hd:2≤d}(X:JetChart d hd)(F:ℂ→ℂ):ℝ:=
    ∑k:Fin (X.jetCount+1),
       ‖(jetScale X:ℂ)*(iteratedDeriv k.val F 0-iteratedDeriv k.val X.G 0)‖^2

def JetCorridorFits {d:ℕ}{hd:2≤d}{F:ℂ→ℂ}(L:Frame d F)(X:JetChart d hd):Prop:=
    CopyCorridorFits L X.toCopyCorridorRoomChart∧jetError X F<1

theorem actual_chart_frontier_jet_error_large {d:ℕ}(hd:2≤d)
    (X:JetChart d hd)(n:ℕ)(hn:3≤n+1)(σ a c:ℂ)
    (hCopy:Nonempty (PrimitiveCopyMember (p:=n+1) hd a))
    (hc:c∈frontier (X.model.openClass d (n+1) (coeffScale d n σ) X.cap X.Up a)):
    3≤jetError X (actualReturn d n σ c):=by
  obtain ⟨k,hk,hGap⟩:=X.jetBarrier n hn σ a c hCopy hc
  let j:Fin (X.jetCount+1):=⟨k,hk⟩
  have hPos:0<(X.jetCount:ℝ)+1:=by positivity
  have he:2≤‖(jetScale X:ℂ)*(iteratedDeriv j.val (actualReturn d n σ c) 0-iteratedDeriv j.val X.G 0)‖:=by
    rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp[jetScale];positivity)]
    have h:=mul_le_mul_of_nonneg_left hGap (show 0≤jetScale X by dsimp[jetScale];positivity)
    have hEq:jetScale X*(1/((X.jetCount:ℝ)+1))=2:=by dsimp[jetScale];field_simp
    rw[hEq] at h
    exact h
  have hs:4≤‖(jetScale X:ℂ)*(iteratedDeriv j.val (actualReturn d n σ c) 0-iteratedDeriv j.val X.G 0)‖^2:=by
    nlinarith[norm_nonneg ((jetScale X:ℂ)*(iteratedDeriv j.val (actualReturn d n σ c) 0-iteratedDeriv j.val X.G 0))]
  have hsum:‖(jetScale X:ℂ)*(iteratedDeriv j.val (actualReturn d n σ c) 0-iteratedDeriv j.val X.G 0)‖^2≤
      jetError X (actualReturn d n σ c):=by
    dsimp[jetError]
    exact Finset.single_le_sum (f:=fun k:Fin (X.jetCount+1)=>
      ‖(jetScale X:ℂ)*(iteratedDeriv k.val (actualReturn d n σ c) 0-iteratedDeriv k.val X.G 0)‖^2)
      (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  exact (by norm_num:3≤(4:ℝ)).trans (hs.trans hsum)
end GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
