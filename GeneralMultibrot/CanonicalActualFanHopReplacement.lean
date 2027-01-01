/-
Private general-degree Multibrot. A flower-trivial one-mark hop
between nonperiodic material has both endpoints in the SAME
genuine physical fan block and SAME integer turn. The exact
bounding marks are true global ray marks, so the side-trivial/hop
assumption excludes distinct blocks. The entire compact common
low rectangle is then actual fan-avoiding, giving a replacement
with the original real endpoints and no extra turn.
-/
module
public import GeneralMultibrot.CanonicalActualFanLowRectangle
public import GeneralMultibrot.CanonicalActualTrivialHopAvoidance

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 2000000

/-- All real translates of actual global landed ray marks remain
actual real marks, not additional artificial cusp labels. -/
lemma actual_real_ray_mark_shift {d : ℕ} (hd : 2≤d) {c : ℂ} {M : Set ℂ}
    {θ P : ℂ→ℂ} {h : ℝ} (R : ReflectedOrdinaryEnd θ P h)
    {x : ℝ} (hx : x∈actualRealRayMarks hd c M R) (n : ℤ) :
    x+(n:ℝ)∈actualRealRayMarks hd c M R := by
  obtain ⟨u,p,hu,hp,hL,hPhase⟩ := hx
  exact ⟨u,p,hu,hp,hL,by rw [R.axisPhase_period];exact hPhase⟩

/-- Both actual fan block endpoints of two nonperiodic contacts
are treated in the true ordinary cover. With at most one crossed
true cusp mark, the same exact fan rectangle contains both;
its actual proper low representative avoids the obstacle. -/
theorem actual_fan_trivial_hop_representative {ι : Type*} {d : ℕ} (hd : 2≤d) {c : ℂ}
    {K M Y D : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKF : K⊆filledJuliaSet d c)
    (hYK : Y⊆Kᶜ) (F : AF Y (𝓝ˢ K) P h) (R : ReflectedOrdinaryEnd θ P h)
    (p : ι→ℂ) (hp : Injective p)
    (U : ι→Set ℂ) (hU : Pairwise fun i j=>Disjoint (U i) (U j))
    (I : ∀ i,PhysicalFanInterval hd c K M (U i) (φ:=φ) R (p i))
    {H : ℝ} (hH : 0<H)
    (hD : ∀ i,∃ ε>0,∀ w∈exterior,‖w‖<Real.exp ε→φ w∈U i→ greenPotential d c (φ w)<H→φ w∈D)
    {i j : ι} {n m : ℤ} {x y : ℝ}
    (hx : x∈Ioo ((I i).lo+n) ((I i).hi+n))
    (hy : y∈Ioo ((I j).lo+m) ((I j).hi+m))
    (hOne : ∀ u∈Ioo (min x y) (max x y),u∈actualRealRayMarks hd c M R→
      ∀ v∈Ioo (min x y) (max x y),v∈actualRealRayMarks hd c M R→u=v) :
    (i,n)=(j,m)∧
      ∃ l u τ : ℝ,0<τ∧x∈Ioo l u∧y∈Ioo l u∧
        (∀ z∈S h,z∈lowRect l u τ→P z∈D)∧
        ∃ β : ProperIdealPath h 0 0 univ univ,β.path 0=(x:ℂ)∧β.path 1=(y:ℂ)∧
          ∀ t∈Ioo (0:↥(unitInterval : Set ℝ)) 1,P (β.path t)∈D := by
  let a : ι→ℝ := fun i=>(I i).lo
  let b : ι→ℝ := fun i=>(I i).hi
  have hM : fanBoundaryMarks a b⊆actualRealRayMarks hd c M R := by
    rintro z ⟨i,n,h|h⟩
    · rw [h];exact actual_real_ray_mark_shift hd R (I i).leftMark n
    · rw [h];exact actual_real_ray_mark_shift hd R (I i).rightMark n
  have hEq := actual_fan_same_block_of_one_mark E hK R p hp U hU a b
    (fun i=>(I i).pos) (fun i=>(I i).short) (fun i=>(I i).left) (fun i=>(I i).right)
    (fun i=>(I i).leftPhase) (fun i=>(I i).rightPhase)
    (fun i x hx=>(I i).approach x hx) hx hy
    (fun u hu huM v hv hvM=>hOne u hu (hM huM) v hv (hM hvM))
  refine ⟨hEq,?_⟩
  have hij : i=j := congrArg Prod.fst hEq
  have hnm : n=m := congrArg Prod.snd hEq
  subst j
  subst m
  let l := ((I i).lo+(n:ℝ)+min x y)/2
  let u := ((I i).hi+(n:ℝ)+max x y)/2
  have hlM : (I i).lo+(n:ℝ)<min x y := lt_min hx.1 hy.1
  have huM : max x y<(I i).hi+(n:ℝ) := max_lt hx.2 hy.2
  have hl : (I i).lo+(n:ℝ)<l := by dsimp [l];linarith
  have hu : u<(I i).hi+(n:ℝ) := by dsimp [u];linarith
  have hl' : l<min x y := by dsimp [l];linarith
  have hu' : max x y<u := by dsimp [u];linarith
  have hxL : x∈Ioo l u := ⟨hl'.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hu'⟩
  have hyL : y∈Ioo l u := ⟨hl'.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hu'⟩
  obtain ⟨ε,hε,hεD⟩ := hD i
  obtain ⟨τ,hτ,hLow⟩ := actual_fan_interval_avoiding_rectangle hd E hKF hYK F R (I i)
    hε hH hεD hl hu
  obtain ⟨β,h0,h1,hβ⟩ := actual_low_lower_marked_representative F hτ
    (⟨hxL.1.le,hxL.2.le⟩:x∈Icc l u) (⟨hyL.1.le,hyL.2.le⟩:y∈Icc l u)
    (mem_univ x) (mem_univ y) hLow
  exact ⟨l,u,τ,hτ,hxL,hyL,hLow,β,h0,h1,hβ⟩

end GeneralMultibrot.CanonicalFullContinuum
