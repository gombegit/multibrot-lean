/-
Every true beta-chain petal is the complete compact inverse
component of the corresponding actual periodic phase, not a
clipped local model set. This uses the already checked exact
one-step fine island degree and true connected component
composition.
-/
module
public import GeneralMultibrot.ActualFineIslandLocalDegree
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.ActualPreimageFullness
public import GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualRelativeChildAllPhasesNoncut
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittlePhaseHomeomorph
namespace GeneralMultibrot.ActualDLTrueChainComponents
set_option maxHeartbeats 1700000

/-- A connected compact genuine inverse branch image with c-free
target is the entire inverse component. Fullness is inherited,
and no further branch can attach to it. -/
theorem actual_connected_inverse_petals_full_components {d:ℕ}(hd:2≤d)(c:ℂ)
    {R:ℕ→Set ℂ}
    (hC:∀t:ℕ,IsCompact (R t)∧IsConnected (R t))
    (hN:∀t:ℕ,(R t).Nontrivial)
    (hF:∀t:ℕ,criticalIter d c ''R (t+1)=R t)
    (hNo:∀t:ℕ,c∉R t)(hFull:IsPreconnected (R 0)ᶜ):
    (∀t:ℕ,IsPreconnected (R t)ᶜ)∧
    (∀t:ℕ,∀x∈R (t+1),R (t+1)=connectedComponentIn ((criticalIter d c)⁻¹'R t) x)∧
    (∀t:ℕ,∀x∈R t,R t=connectedComponentIn (((criticalIter d c)^[t])⁻¹'R 0) x):=by
  let f:=criticalIter d c
  have hStep:∀t:ℕ,IsPreconnected (R t)ᶜ∧
      (∀x∈R (t+1),R (t+1)=connectedComponentIn (f⁻¹'R t) x):=by
    intro t
    induction t with
    | zero=>
      refine ⟨hFull,?_⟩
      intro x hx
      have hFx:f x∈R 0:=hF 0 ▸ mem_image_of_mem _ hx
      let C:=connectedComponentIn (f⁻¹'R 0) x
      have hSub:R 1⊆C:=(hC 1).2.isPreconnected.subset_connectedComponentIn hx
        (show MapsTo f (R 1) (R 0) from fun z hz=>hF 0 ▸ mem_image_of_mem _ hz)
      have hBij:BijOn f C (R 0):=(actual_one_step_fine_island_shape hd c (hC 0).1 (hC 0).2 hFull (hN 0) hFx).2 (hNo 0)
      refine subset_antisymm hSub ?_
      intro z hz
      have hFz:f z∈R 0:=hBij.mapsTo hz
      rw[←hF 0] at hFz
      obtain ⟨w,hw,he⟩:=hFz
      exact hBij.injOn (hSub hw) hz he ▸ hw
    | succ t ih=>
      obtain ⟨x,hx⟩:=(hN (t+1)).nonempty
      have hFx:f x∈R t:=hF t ▸ mem_image_of_mem _ hx
      have hFull':IsPreconnected (R (t+1))ᶜ:=by
        rw[ih.2 x hx]
        simpa only [iterate_one] using
          (actual_inverse_component_compact_full (t:=1) hd c (hC t).1 ih.1 hFx).2.2
      refine ⟨hFull',?_⟩
      intro y hy
      have hFy:f y∈R (t+1):=hF (t+1) ▸ mem_image_of_mem _ hy
      let C:=connectedComponentIn (f⁻¹'R (t+1)) y
      have hSub:R (t+2)⊆C:=(hC _).2.isPreconnected.subset_connectedComponentIn hy
        (show MapsTo f (R (t+2)) (R (t+1)) from fun z hz=>hF (t+1) ▸ mem_image_of_mem _ hz)
      have hBij:BijOn f C (R (t+1)):=(actual_one_step_fine_island_shape hd c (hC _).1 (hC _).2 hFull' (hN _) hFy).2 (hNo _)
      refine subset_antisymm hSub ?_
      intro z hz
      have hFz:f z∈R (t+1):=hBij.mapsTo hz
      rw[←hF (t+1)] at hFz
      obtain ⟨w,hw,he⟩:=hFz
      exact hBij.injOn (hSub hw) hz he ▸ hw
  refine ⟨fun t=>(hStep t).1,fun t=>(hStep t).2,?_⟩
  intro t
  induction t with
  | zero=>intro x hx;simpa only [iterate_zero,preimage_id] using ((hC 0).2.isPreconnected.connectedComponentIn hx).symm
  | succ t ih=>
    intro x hx
    have hFx:f x∈R t:=hF t ▸ mem_image_of_mem _ hx
    have h:=ih (f x) hFx
    have hTarget:f^[t] (f x)∈R 0:=by
      change f x∈(f^[t])⁻¹' R 0
      exact connectedComponentIn_subset _ _ (h ▸ hFx)
    have he:=actual_inverse_component_compose (F:=f) (G:=f^[t]) (by simpa only[iterate_one] using return_continuous d c 1) hTarget
    rw[iterate_succ,he,←h]
    exact (hStep t).2 x hx

/-- The full inverse components of genuine relative periodic
phases follow from actual polynomial-like filled preimage
components and one-component composition. -/
theorem actual_periodic_little_phase_one_step_component {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c:ℂ}(L:LittleReturn d c p)(hK:IsPreconnected (littleFill L))
    (hR:(criticalIter d c)^[p] ''littleFill L=littleFill L):
    ∀i<p,∀z∈((criticalIter d c)^[i] ''littleFill L),
      (criticalIter d c)^[i] ''littleFill L=
      connectedComponentIn ((criticalIter d c)⁻¹'((criticalIter d c)^[i+1] ''littleFill L)) z:=by
  let f:=criticalIter d c
  let K:=littleFill L
  intro i hi z hz
  have hzF:f z∈f^[i+1] ''K:=by rw[iterate_succ',image_comp];exact mem_image_of_mem _ hz
  have hQ:=little_phase_component hd L hK hi.le hz
  have hNext:=little_phase_component hd L hK (by omega:i+1≤p) hzF
  have hTarget:f^[p-(i+1)] (f z)∈K:=by
    change f z∈(f^[p-(i+1)])⁻¹' K
    exact connectedComponentIn_subset _ _ (hNext ▸ hzF)
  have hCompose:=actual_inverse_component_compose (F:=f) (G:=f^[p-(i+1)]) (by simpa only[iterate_one] using return_continuous d c 1) hTarget
  have he:p-i=(p-(i+1))+1:=by omega
  rw[hQ,he,iterate_succ,hCompose,←hNext]

end GeneralMultibrot.ActualDLTrueChainComponents
