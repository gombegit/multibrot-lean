/-
Private general-degree Multibrot AL/DL frame. Inflate a genuine
periodic compact full flower cycle by an arbitrary common true inverse
depth, selecting each whole component containing its original mark.
The resulting compact physical components again form a disjoint
forward-permuted cycle, so a full return between distinct inverse
depths has exactly d^s degree, NEVER an absolute-period factor.
-/
module
public import GeneralMultibrot.ActualFineIslandReturnPeriod

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualFineIslandReturnDegree
open GeneralMultibrot.ActualFineIslandReturnPeriod
noncomputable section
namespace GeneralMultibrot.ActualPeriodicInverseDepthDegree
set_option maxHeartbeats 1600000

/-- Genuine inflated periodic compact components at any fixed inverse
depth. All disjointness and forward incidence are actual preimage
identities; old periodic marks select the components. -/
theorem actual_inflated_periodic_component_family {ι:Type*}[DecidableEq ι][Fintype ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    (x:ι→ℂ)(hx:∀i,x i∈B i)(k:ℕ):
    let F:=criticalIter d c
    let A:=fun i=>connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) i)) (x i)
    (∀i,B i⊆A i)∧(∀i,IsCompact (A i)∧IsConnected (A i)∧IsPreconnected (A i)ᶜ∧(A i).Nontrivial)∧
    (∀i j,i≠j→Disjoint (A i) (A j))∧∀i,MapsTo F (A i) (A (σ i)):=by
  classical
  let F:=criticalIter d c
  let τ:ι→ι:=((σ:ι→ι)^[k])
  let A:=fun i=>connectedComponentIn ((F^[k]) ⁻¹'B (τ i)) (x i)
  have hM(i:ι):MapsTo (F^[k]) (B i) (B (τ i)):=actual_cycle_iterate_maps σ B hF k i
  have hSub(i:ι):B i⊆A i:=(hBconn i).isPreconnected.subset_connectedComponentIn (hx i) (hM i)
  refine ⟨hSub,?_,?_,?_⟩
  · intro i
    obtain ⟨hAc,hAconn,hAf⟩:=actual_inverse_component_compact_full hd c (hBc (τ i)) (hBf (τ i)) (hM i (hx i))
    exact ⟨hAc,hAconn,hAf,(hBn i).mono (hSub i)⟩
  · intro i j hne;rw [disjoint_left];intro z hz hz'
    have ht:τ i≠τ j:=fun he=>hne (σ.injective.iterate k he)
    exact disjoint_left.mp (hBd _ _ ht) (show (F^[k]) z∈B (τ i) from connectedComponentIn_subset ((F^[k]) ⁻¹'B (τ i)) (x i) hz)
      (show (F^[k]) z∈B (τ j) from connectedComponentIn_subset ((F^[k]) ⁻¹'B (τ j)) (x j) hz')
  · intro i
    have hAnchor:F (x i)∈A (σ i):=hSub _ (hF i (hx i))
    have hSet:F '' A i⊆(F^[k]) ⁻¹'B (τ (σ i)):=by
      rintro z ⟨v,hv,rfl⟩
      have hv':(F^[k]) v∈B (τ i):=connectedComponentIn_subset ((F^[k]) ⁻¹'B (τ i)) (x i) hv
      have he:τ (σ i)=σ (τ i):=by
        change ((σ:ι→ι)^[k]) (σ i)=σ (((σ:ι→ι)^[k]) i)
        rw [←iterate_succ_apply,iterate_succ_apply']
      change (F^[k]) (F v)∈B (τ (σ i))
      rw [he,←iterate_succ_apply,iterate_succ_apply']
      exact hF _ hv'
    have hComp:connectedComponentIn ((F^[k]) ⁻¹'B (τ (σ i))) (F (x i))=A (σ i):=(connectedComponentIn_eq hAnchor).symm
    have hImg:F '' A i⊆A (σ i):=by
      rw [←hComp]
      have hAi:IsPreconnected (A i):=isPreconnected_connectedComponentIn
      have hFc:Continuous F:=by simpa [F] using return_continuous d c 1
      have hPre:IsPreconnected (F '' A i):=hAi.image F hFc.continuousOn
      exact hPre.subset_connectedComponentIn (mem_image_of_mem _ (hSub i (hx i))) hSet
    exact fun z hz=>hImg (mem_image_of_mem _ hz)

/-- Actual full return degree at an arbitrary common inverse depth k.
The source is the selected whole inverse component containing the
marked inflated periodic flower. The formula d^s does not depend on k,
on the absolute period p, or on any artificial global covering count. -/
theorem actual_inflated_full_cycle_degree {ι:Type*}[DecidableEq ι][Fintype ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    (x:ι→ℂ)(hx:∀i,x i∈B i)(k:ℕ){i₀:ι}(hc:c∈B i₀){p:ℕ}
    (hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)(s:ℕ)(i:ι):
    let F:=criticalIter d c
    let A:=fun i=>connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) i)) (x i)
    ∀w∈A (((σ:ι→ι)^[s*p]) i),w∉criticalValueSet d c (s*p)→
      {z:ℂ|z∈connectedComponentIn ((F^[s*p]) ⁻¹'A (((σ:ι→ι)^[s*p]) i)) (x i)∧(F^[s*p]) z=w}.ncard=d^s:=by
  classical
  let F:=criticalIter d c
  let A:=fun i=>connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) i)) (x i)
  obtain ⟨hSub,hA,hAd,hAF⟩:=actual_inflated_periodic_component_family hd c σ B hBc hBconn hBf hBn hBd hF x hx k
  dsimp only
  intro w hw hReg
  exact actual_periodic_fine_full_cycle_degree hd c σ A (fun i=>(hA i).1) (fun i=>(hA i).2.1)
    (fun i=>(hA i).2.2.1) (fun i=>(hA i).2.2.2) hAd hAF (hSub i₀ hc) hCycle s i (hSub i (hx i)) hw hReg


/-- The source of a return between inflated periodic components is
precisely the actual component at the larger absolute inverse depth.
Anchors inside the periodic flowers cannot change component labels. -/
theorem actual_inflated_component_exact_next_depth {ι:Type*}{d:ℕ}(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hB:∀i,IsPreconnected (B i))(hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    (x:ι→ℂ)(hx:∀i,x i∈B i)(k t:ℕ)(i:ι):
    let F:=criticalIter d c
    let j:=((σ:ι→ι)^[t]) i
    let A:=connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) j)) (x j)
    connectedComponentIn ((F^[t]) ⁻¹'A) (x i)=
      connectedComponentIn ((F^[k+t]) ⁻¹'B (((σ:ι→ι)^[k+t]) i)) (x i):=by
  let F:=criticalIter d c
  let j:=((σ:ι→ι)^[t]) i
  let A:=connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) j)) (x j)
  have hM:MapsTo (F^[k]) (B j) (B (((σ:ι→ι)^[k]) j)):=actual_cycle_iterate_maps σ B hF k j
  have hBsub:B j⊆A:=(hB j).subset_connectedComponentIn (hx j) hM
  have hfX:(F^[t]) (x i)∈B j:=actual_cycle_iterate_maps σ B hF t i (hx i)
  have hAnchor:(F^[t]) (x i)∈A:=hBsub hfX
  have hA:connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) j)) ((F^[t]) (x i))=A:=(connectedComponentIn_eq hAnchor).symm
  have hC:=actual_inverse_component_compose (return_continuous d c t) (hM hfX)
  change connectedComponentIn ((F^[k]∘F^[t]) ⁻¹'B (((σ:ι→ι)^[k]) j)) (x i)=
    connectedComponentIn ((F^[t]) ⁻¹'connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) j)) ((F^[t]) (x i))) (x i) at hC
  rw [hA,←iterate_add] at hC
  change connectedComponentIn ((F^[t]) ⁻¹'A) (x i)=_
  rw [iterate_add_apply]
  exact hC.symm

/-- The actual physical degree from inverse depth k+s*p to k is d^s
on the selected periodic component, not d^(k+s*p), even when the
underlying coarse filled return itself is already far pulled back. -/
theorem actual_full_cycle_between_depths_degree {ι:Type*}[DecidableEq ι][Fintype ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    (x:ι→ℂ)(hx:∀i,x i∈B i)(k:ℕ){i₀:ι}(hc:c∈B i₀){p:ℕ}
    (hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)(s:ℕ)(i:ι):
    let F:=criticalIter d c
    let j:=((σ:ι→ι)^[s*p]) i
    let A:=connectedComponentIn ((F^[k]) ⁻¹'B (((σ:ι→ι)^[k]) j)) (x j)
    let C:=connectedComponentIn ((F^[k+s*p]) ⁻¹'B (((σ:ι→ι)^[k+s*p]) i)) (x i)
    ∀w∈A,w∉criticalValueSet d c (s*p)→
      {z:ℂ|z∈C∧(F^[s*p]) z=w}.ncard=d^s:=by
  dsimp only
  intro w hw hReg
  have hCount:=actual_inflated_full_cycle_degree hd c σ B hBc hBconn hBf hBn hBd hF x hx k hc hCycle s i w hw hReg
  rw [actual_inflated_component_exact_next_depth c σ B (fun i=>(hBconn i).isPreconnected) hF x hx k (s*p) i] at hCount
  exact hCount

end GeneralMultibrot.ActualPeriodicInverseDepthDegree
