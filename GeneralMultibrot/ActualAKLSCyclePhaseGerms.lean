/- Actual phase comparison family compatible as germs with the
single-step polynomial maps, not merely at critical orbit points
or under the n-return. The true univalent noncritical target tail
determines the correct branch near the next phase. -/
module
public import GeneralMultibrot.ActualAKLSOpenPhaseTailComparison

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualAKLSFinitePhaseComparisons
open GeneralMultibrot.ActualAKLSOpenPhaseTailComparison GeneralMultibrot.ActualLittleFillProperties
namespace GeneralMultibrot.ActualAKLSCyclePhaseGerms
set_option maxHeartbeats 5500000

def nextPhase {n:ℕ}(hn:0<n)(i:Fin n):Fin n:=⟨(i.val+1)%n,Nat.mod_lt _ hn⟩

structure CyclePhaseGerms {d n:ℕ}(hd:2≤d)(hn:0<n){a b:ℂ}
    (A:TrackedReturn d hd a n)(B:TrackedReturn d hd b n)(H:ℂ→ℂ) where
  J : Fin n→ℂ→ℂ
  β : Fin n→NoWanderingDomains.BeltramiCoeff
  hJ : ∀i,NoWanderingDomains.IsQCAnalytic (J i) (β i)
  hJ0 : J ⟨0,hn⟩=H
  hImg : ∀i,J i '' ((criticalIter d a)^[i.val] '' littleFill A.L)=
    (criticalIter d b)^[i.val] '' littleFill B.L
  hTransfer : ∀i z,z∈littleFill A.L→J i ((criticalIter d a)^[i.val] z)=(criticalIter d b)^[i.val] (H z)
  U : Fin n→Set ℂ
  hU : ∀i,IsOpen (U i)∧((criticalIter d a)^[i.val] '' littleFill A.L)⊆U i
  hRet : ∀i,∀z∈U i,(criticalIter d b)^[n] (J i z)=J i ((criticalIter d a)^[n] z)
  hTail : ∀i,∀z∈U i,(criticalIter d b)^[n-i.val] (J i z)=H ((criticalIter d a)^[n-i.val] z)
  hStepMem : ∀i,MapsTo (criticalIter d a) ((criticalIter d a)^[i.val] '' littleFill A.L)
    ((criticalIter d a)^[(nextPhase hn i).val] '' littleFill A.L)
  hStep : ∀i,∀z∈((criticalIter d a)^[i.val] '' littleFill A.L),
    (fun w=>criticalIter d b (J i w))=ᶠ[𝓝 z](fun w=>J (nextPhase hn i) (criticalIter d a w))

theorem actual_cycle_phase_germs {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a b:ℂ}(A:TrackedReturn d hd a n)(B:TrackedReturn d hd b n)
    {H:ℂ→ℂ}{β:NoWanderingDomains.BeltramiCoeff}
    (hH:NoWanderingDomains.IsQCAnalytic H β)
    (hImg:H '' littleFill A.L=littleFill B.L)
    {U₀:Set ℂ}(hU₀:IsOpen U₀)(hK₀:littleFill A.L⊆U₀)
    (hConj:∀z∈U₀,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z)):
    Nonempty (CyclePhaseGerms hd hn A B H):=by
  let f:=criticalIter d a
  let g:=criticalIter d b
  have hEx(i:Fin n):∃J:ℂ→ℂ,∃bJ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic J bJ∧
      J '' (f^[i.val] '' littleFill A.L)=g^[i.val] '' littleFill B.L∧
      (∀z∈littleFill A.L,J (f^[i.val] z)=g^[i.val] (H z))∧(i.val=0→J=H)∧
      ∃W:Set ℂ,IsOpen W∧(f^[i.val] '' littleFill A.L)⊆W∧
      (∀z∈W,g^[n] (J z)=J (f^[n] z))∧∀z∈W,g^[n-i.val] (J z)=H (f^[n-i.val] z):=
    actual_finite_little_phase_comparison_open_tail hd hn A B hH hImg hU₀ hK₀ hConj i.isLt
  choose J bJ hJ hImgJ hTr hJ0 U hU hK hRet hTail using hEx
  have hStepMem(i:Fin n):MapsTo f (f^[i.val] '' littleFill A.L) (f^[(nextPhase hn i).val] '' littleFill A.L):=by
    rintro _ ⟨z,hz,rfl⟩
    change f (f^[i.val] z)∈f^[(i.val+1)%n] '' littleFill A.L
    rw [show f (f^[i.val] z)=f^[i.val+1] z from (iterate_succ_apply' f i.val z).symm]
    by_cases hi:i.val+1=n
    · rw [hi,Nat.mod_self,iterate_zero,image_id]
      exact littleFill_return_invariant A.L hz
    · have hi':i.val+1<n:=by have:=i.isLt;omega
      rw [Nat.mod_eq_of_lt hi']
      exact mem_image_of_mem _ hz
  refine ⟨⟨J,bJ,hJ,hJ0 _ rfl,hImgJ,hTr,U,fun i=>⟨hU i,hK i⟩,hRet,hTail,hStepMem,?_⟩⟩
  intro i z hz
  let j:=nextPhase hn i
  have hzU:z∈U i:=hK i hz
  have hzV:f z∈U j:=hK j (hStepMem i hz)
  have hNearI:∀ᶠ w in 𝓝 z,w∈U i:=(hU i).mem_nhds hzU
  have hNearJ:∀ᶠ w in 𝓝 z,f w∈U j:=(return_continuous d a 1).continuousAt.eventually ((hU j).mem_nhds hzV)
  by_cases hi:i.val+1=n
  · have hj:j.val=0:=by dsimp [j,nextPhase];rw [hi,Nat.mod_self]
    have he:n-i.val=1:=by omega
    have hJj:J j=H:=hJ0 j hj
    filter_upwards [hNearI] with w hw
    change g (J i w)=J j (f w)
    have h:=hTail i w hw
    rw [he,iterate_one] at h
    rw [hJj];exact h
  · have hi':i.val+1<n:=by have:=i.isLt;omega
    have hj:j.val=i.val+1:=Nat.mod_eq_of_lt hi'
    have hStepValue:g (J i z)=J j (f z):=by
      obtain ⟨v,hv,rfl⟩:=hz
      rw [hTr i _ hv]
      calc
        g (g^[i.val] (H v))=g^[j.val] (H v):=by rw [hj,iterate_succ_apply']
        _=J j (f^[j.val] v):=(hTr j _ hv).symm
        _=J j (f (f^[i.val] v)):=by rw [hj,iterate_succ_apply']
    let D:=g^[j.val] '' B.L.U
    have hD:=(actual_little_phase_tail_chart hd hn B (i:=j.val) (by omega) (j.isLt.le))
    have hDo:IsOpen D:=hD.1
    have hDinj:InjOn (g^[n-j.val]) D:=hD.2.2.2.2.1.injOn
    have hPt:J j (f z)∈D:=by
      have hZ:f z∈f^[j.val] '' littleFill A.L:=hStepMem i hz
      exact image_mono (littleFill_subset_U B.L) (hImgJ j ▸ mem_image_of_mem (J j) hZ)
    have hCG:Continuous (g∘J i):=(return_continuous d b 1).comp (hJ i).1.1.continuous
    have hCJ:Continuous (J j∘f):=(hJ j).1.1.continuous.comp (return_continuous d a 1)
    have hNG:∀ᶠ w in 𝓝 z,g (J i w)∈D:=hCG.continuousAt.eventually (hDo.mem_nhds (by change g (J i z)∈D;rw [hStepValue];exact hPt))
    have hNJ:∀ᶠ w in 𝓝 z,J j (f w)∈D:=hCJ.continuousAt.eventually (hDo.mem_nhds hPt)
    filter_upwards [hNearI,hNearJ,hNG,hNJ] with w hw hv hG hJ'
    change g (J i w)=J j (f w)
    apply hDinj hG hJ'
    rw [hTail j _ hv,←iterate_succ_apply,←iterate_succ_apply]
    change g^[n-j.val+1] (J i w)=H (f^[n-j.val+1] w)
    rw [show n-j.val+1=n-i.val by omega,hTail i _ hw]

end GeneralMultibrot.ActualAKLSCyclePhaseGerms
