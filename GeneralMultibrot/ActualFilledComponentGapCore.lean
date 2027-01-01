/- Genuine compact middle in the normalized source formed by deleting
the actual connected components of pulled-back closed child collars.
The separation from each earlier child follows directly from the
Lipschitz bound of the actual return on the disk: a short segment
stays in the same physical preimage component. This avoids needing
a separate annular modulus for a possibly enlarged critical preimage. -/
module
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
public import GeneralMultibrot.ActualFilledCoverCoreContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_preimage_component_gap_in_disk {g:ℂ→ℂ}{Z:Set ℂ}{b:ℂ}
    {M τ:ℝ}(hM:0<M)(hτ:0<τ)
    (hLip:∀x∈ball (0:ℂ) 1,∀y∈ball (0:ℂ) 1,dist (g x) (g y)≤M*dist x y)
    {p q:ℂ}(hp:p∈connectedComponentIn (g⁻¹'Z) b)
    (hpD:p∈ball (0:ℂ) 1)(hqD:q∈ball (0:ℂ) 1)
    (hBall:ball (g p) τ⊆Z)
    (hq:q∉connectedComponentIn (g⁻¹'Z) b):
    τ/M≤dist p q:=by
  by_contra! hn
  let V:=ball (0:ℂ) 1∩ball p (τ/M)
  have hV:Convex ℝ V:=(convex_ball _ _).inter (convex_ball _ _)
  have hpV:p∈V:=⟨hpD,mem_ball_self (div_pos hτ hM)⟩
  have hqV:q∈V:=⟨hqD,mem_ball.2 (by rwa [dist_comm])⟩
  have hPre:V⊆g⁻¹'Z:=by
    intro z hz
    apply hBall
    rw [mem_ball]
    have H:=hLip z hz.1 p hpD
    exact H.trans_lt (by
      simpa [mul_comm] using (lt_div_iff₀ hM).1 (mem_ball.1 hz.2))
  have hSub:V⊆connectedComponentIn (g⁻¹'Z) p:=hV.isPreconnected.subset_connectedComponentIn hpV hPre
  have hEq:connectedComponentIn (g⁻¹'Z) p=connectedComponentIn (g⁻¹'Z) b:=(connectedComponentIn_eq hp).symm
  exact hq (hEq ▸ hSub hqV)

/-- The uniformly thick source middle contains the physical Hull
preimages and omitted witness once their actual collar membership
is supplied. All geometric core data follow from connected/full
physical preimage components, without a path choice. -/
theorem actual_filled_component_gap_core {q:ℕ}(hq:2≤q)
    {g:ℂ→ℂ}{Y Z U:Fin q→Set ℂ}{b:Fin q→ℂ}
    (hYc:∀i,IsPreconnected (Y i))(hb:∀i,b i∈Y i)
    (hYn:∀i,(Y i).Nontrivial)(hYD:∀i,Y i⊆ball (0:ℂ) 1)
    (hUY:∀i,MapsTo g (Y i) (U i))
    (hComp:∀i,Z i=connectedComponentIn (g⁻¹'U i) (b i))
    (hZc:∀i,IsCompact (Z i))(hZconn:∀i,IsPreconnected (Z i))
    (hZfull:∀i,IsPreconnected (Z i)ᶜ)(hZdis:∀i j,i≠j→Disjoint (Z i) (Z j))
    {M τ t:ℝ}(hM:0<M)(hτ:0<τ)(ht:0<t)(ht1:t<1)
    (hZt:∀i,Z i⊆ball (0:ℂ) t)
    (hLip:∀x∈ball (0:ℂ) 1,∀y∈ball (0:ℂ) 1,dist (g x) (g y)≤M*dist x y)
    (hTarget:∀i,∀p∈Y i,ball (g p) τ⊆U i):
    let T:=ball (0:ℂ) 1\⋃i,Y i
    let Core:=ball (0:ℂ) t\⋃i,Z i
    let μ:=min ((1-t)/2) (τ/M)
    IsPreconnected Core∧0<μ∧
      (∀z∈Core,ball z μ⊆T)∧∀z∈Core,∀w∈Core,dist z w≤2:=by
  intro T Core μ
  have hYZ:∀i,Y i⊆Z i:=by
    intro i
    rw [hComp i]
    exact (hYc i).subset_connectedComponentIn (hb i) (hUY i)
  have hZn:∀i,(Z i).Nontrivial:=fun i=>(hYn i).mono (hYZ i)
  have hO:PhysicalHoles (ball (0:ℂ) t) Z:=⟨hq,isOpen_ball,hZc,hZt,hZdis⟩
  have hCore:IsPreconnected Core:=physical_domain_preconnected hO
    ((convex_ball (0:ℂ) t).isSimplyConnected ⟨0,mem_ball_self ht⟩) hZconn hZfull hZn
  have hμ:0<μ:=lt_min (half_pos (sub_pos.2 ht1)) (div_pos hτ hM)
  refine ⟨hCore,hμ,?_,?_⟩
  · intro z hz w hw
    have hzD:z∈ball (0:ℂ) 1:=ball_subset_ball ht1.le hz.1
    have hwD:w∈ball (0:ℂ) 1:=by
      apply mem_ball_zero_iff.2
      have H:=dist_triangle w z 0
      rw [dist_zero_right,dist_zero_right] at H
      have Hμ:μ≤(1-t)/2:=min_le_left _ _
      linarith [mem_ball.1 hw,mem_ball_zero_iff.1 hz.1]
    refine ⟨hwD,?_⟩
    intro H
    obtain ⟨i,hi⟩:=mem_iUnion.1 H
    have hq:z∉connectedComponentIn (g⁻¹'U i) (b i):=by
      rw [←hComp i]
      exact fun h=>hz.2 (mem_iUnion.2 ⟨i,h⟩)
    have hp:w∈connectedComponentIn (g⁻¹'U i) (b i):=hComp i ▸ (hYZ i hi)
    have hGap:=actual_preimage_component_gap_in_disk hM hτ hLip hp hwD hzD (hTarget i w hi) hq
    exact not_lt_of_ge ((min_le_right _ _).trans hGap) (mem_ball.1 hw)
  · intro z hz w hw
    have H:=dist_triangle z 0 w
    rw [dist_zero_right,dist_zero_left] at H
    linarith [mem_ball_zero_iff.1 hz.1,mem_ball_zero_iff.1 hw.1]

end GeneralMultibrot.ActualNormalizedFilledEnd
