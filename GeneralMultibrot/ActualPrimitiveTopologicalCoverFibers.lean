/- The true covering half-fiber argument is topological. Adapted from
ActualPrimitiveFixedHeightCollar's already proven analytic case; local
continuous inverse sheets replace differentiability of the return
cover. It therefore applies to the actual finite pseudo-map cover. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedHeightCollar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
namespace GeneralMultibrot.ActualPrimitiveTopologicalCoverFibers
set_option maxHeartbeats 2000000

theorem actual_topological_cover_half_fibers {X Y:Set ℂ}{N M:Filter ℂ}
    {P Q F T R:ℂ→ℂ}{h k:ℝ}{e:ℤ}
    (A:AF X N P h)(B:AF Y M Q k)
    (hLocal:∀u∈X,∃O:Set ℂ,IsOpen O∧u∈O∧InjOn F O)
    (Tc:ContinuousOn T (S h))(Rc:ContinuousOn R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z)(hTR:∀z∈S k,T (R z)=z)
    (hComm:∀z∈S h,Q (T z)=F (P z))
    (Tper:∀z∈S h,∀n:ℤ,T (z+n)=T z+(e*n:ℤ))
    (Tlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    (Rlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<ε)
    (hQFib:∀z∈S (k/2),∀w∈S (k/2),Q z=Q w→∃n:ℤ,w=z+n)
    {z w:ℂ}(hz:z∈S h)(hw:w∈S h)
    (hzT:T z∈S (k/2))(hwT:T w∈S (k/2))(he:P z=P w):
    ∃n:ℤ,w=z+n:=by
  obtain ⟨n,hn⟩:=hQFib _ hzT _ hwT (by rw [hComm z hz,hComm w hw,he])
  let V:ℂ→ℂ:=fun u=>R (T u+(n:ℂ))
  have hShift:MapsTo (fun u:ℂ=>T u+(n:ℂ)) (S h) (S k):=fun u hu=>
    CanonicalIdeal.add_mem (Tm hu) n
  have hVm:MapsTo V (S h) (S h):=Rm.comp hShift
  have hVc:ContinuousOn V (S h):=Rc.comp (Tc.add continuousOn_const) hShift
  have hVeq:V z=w:=by dsimp [V];rw [←hn,hRT _ hw]
  have hCoin:∀u∈S h,F (P (V u))=F (P u):=by
    intro u hu
    rw [←hComm _ (hVm hu)]
    change Q (T (R (T u+(n:ℂ))))=F (P u)
    rw [hTR _ (hShift hu),B.per (Tm hu),hComm u hu]
  have hLocal':∀u∈S h,∃O:Set ℂ,IsOpen O∧P u∈O∧InjOn F O:=fun u hu=>hLocal _ (A.maps hu)
  have hAll:∀u∈S h,P u=P (V u):=
    local_lift_eq (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).isPreconnected A.diff.continuousOn
      (A.diff.continuousOn.comp hVc hVm) hLocal' (fun u hu=>(hCoin u hu).symm)
      hz (hVeq.symm ▸ he)
  obtain ⟨ε,hε,hFib⟩:=A.inj
  obtain ⟨δ,hδ,hRlo⟩:=Rlow ε hε
  obtain ⟨τ,hτ,hTlo⟩:=Tlow δ hδ
  let b:=min h (min ε τ)/2
  have hb:0<b:=half_pos (lt_min A.h_pos (lt_min hε hτ))
  have hbh:b<h:=by dsimp [b];linarith [min_le_left h (min ε τ),A.h_pos]
  have hbε:b<ε:=by dsimp [b];linarith [min_le_right h (min ε τ),min_le_left ε τ]
  have hbτ:b<τ:=by dsimp [b];linarith [min_le_right h (min ε τ),min_le_right ε τ]
  let u:ℂ:=(b:ℂ)*I
  have hu:u∈S h:=by simpa [u,S] using And.intro hb hbh
  have hvlo:(V u).im<ε:=hRlo _ (hShift hu) (by simpa [u] using hTlo u hu (by simpa [u] using hbτ))
  obtain ⟨m,hm⟩:=hFib u hu (V u) (hVm hu) (by simpa [u] using hbε) hvlo (hAll u hu)
  have h1:T (V u)=T u+(n:ℂ):=hTR _ (hShift hu)
  rw [hm,Tper u hu m] at h1
  have hnm:(e*m:ℤ)=n:=by exact_mod_cast (add_left_cancel h1)
  refine ⟨m,?_⟩
  have hT1:T (z+(m:ℂ))=T w:=by rw [Tper z hz m,hnm,hn]
  rw [←hRT _ hw,←hT1,hRT _ (CanonicalIdeal.add_mem hz m)]
end GeneralMultibrot.ActualPrimitiveTopologicalCoverFibers
