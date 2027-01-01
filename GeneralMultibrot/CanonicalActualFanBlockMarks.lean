/-
Private general-degree Multibrot. True attached fan sectors with
their genuine ordinary ray-access endpoints have disjoint OPEN
REAL interval blocks, including all deck translates. Different fan
tips cannot share any endpoint (actual landed access uniqueness).
A side-trivial or hop fine piece crosses at most one marked point;
therefore it cannot move between two different fan blocks/turns.
This is the multi-fan AL6.3 contact argument, with no binary petal
count, no arbitrary combinatorial relabeling, and no LC boundary.
-/
module
public import GeneralMultibrot.CanonicalActualMarkedIntervalTransport
public import GeneralMultibrot.CanonicalExactCuspMarks
public import GeneralMultibrot.CanonicalOrdinaryGapIntervals

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
set_option maxHeartbeats 2000000

/-- Genuine physical accesses at distinct attachment tips cannot
have equal actual ordinary phases. -/
lemma actual_distinct_fan_tip_phase {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p q : ℂ}
    (hpq : p≠q) (A : ActualSimpleAccess K θ p) (B : ActualSimpleAccess K θ q) :
    A.phase≠B.phase :=
  actual_landed_arcs_distinct_direction E A.cont B.cont A.out B.out A.unit B.unit
    A.limit B.limit (A.zero.symm ▸ B.zero.symm ▸ hpq) hK

/-- Marks of the two genuine physical bounding-ray accesses of
each fan sector (Bool.false = lower, Bool.true = upper), with all
actual integer translates. This is a subset of the complete
physical ordinary mark set. -/
def fanBoundaryMarks {ι : Type*} (a b : ι→ℝ) : Set ℝ :=
  {x|∃ i : ι,∃ n : ℤ,x=a i+n∨x=b i+n}

/-- Different actual fan blocks have at least two distinct real
marked points between any ordered pair of their interior labels.
Physical sector disjointness is used directly through the genuine
ordinary reflected radial coordinates. Boundary mark distinctness
comes from the genuine physical landing points. -/
theorem actual_distinct_fan_blocks_cross_two_marks {ι : Type*}
    {K : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    (R : ReflectedOrdinaryEnd θ P h)
    (p : ι→ℂ) (hp : Injective p)
    (U : ι→Set ℂ) (hU : Pairwise fun i j=>Disjoint (U i) (U j))
    (a b : ι→ℝ) (hPos : ∀ i,a i<b i) (hShort : ∀ i,b i<a i+1)
    (A B : ∀ i,ActualSimpleAccess K θ (p i))
    (hA : ∀ i,(A i).phase=R.axisPhase (a i))
    (hB : ∀ i,(B i).phase=R.axisPhase (b i))
    (hApp : ∀ i x,x∈Ioo (a i) (b i)→
      ∀ w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (R.axisPhase x))→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→
        ∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U i)
    {i j : ι} {n m : ℤ} (hne : (i,n)≠(j,m)) {x y : ℝ}
    (hx : x∈Ioo (a i+n) (b i+n)) (hy : y∈Ioo (a j+m) (b j+m))
    (hxy : x<y) :
    b i+(n:ℝ)<a j+(m:ℝ)∧
      ∃ u v : ℝ,u∈Ioo x y∧v∈Ioo x y∧u<v∧u∈fanBoundaryMarks a b∧v∈fanBoundaryMarks a b := by
  have hDis : Disjoint (Ioo (a i+n) (b i+n)) (Ioo (a j+m) (b j+m)) := by
    by_cases hij : i=j
    · subst j
      have hnm : n≠m := fun he=>hne (Prod.ext rfl he)
      rw [disjoint_left]
      intro z hz hz'
      rcases lt_or_gt_of_ne hnm with h|h
      · have hm : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m by omega)
        linarith [hShort i,hz.2,hz'.1]
      · have hn : (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m+1≤n by omega)
        linarith [hShort i,hz'.2,hz.1]
    · rw [disjoint_left]
      intro z hz hz'
      have hz₁ : z-(n:ℝ)∈Ioo (a i) (b i) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hz₂ : z-(m:ℝ)∈Ioo (a j) (b j) := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
      have hq₁ : R.axisPhase (z-(n:ℝ))=R.axisPhase z := by
        have hh := R.axisPhase_period (z-(n:ℝ)) n
        rw [show z-(n:ℝ)+(n:ℝ)=z by ring] at hh
        exact hh.symm
      have hq₂ : R.axisPhase (z-(m:ℝ))=R.axisPhase z := by
        have hh := R.axisPhase_period (z-(m:ℝ)) m
        rw [show z-(m:ℝ)+(m:ℝ)=z by ring] at hh
        exact hh.symm
      let w : ℝ→ℂ := fun t=>((1+t:ℝ):ℂ)*R.axisPhase z
      have wc : Continuous w := by dsimp [w];fun_prop
      have wL : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase z)) := by
        simpa [w] using wc.continuousAt.tendsto.mono_left
          (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      have wE : ∀ᶠ t:ℝ in 𝓝[>] 0,w t∈exterior := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        change 1<‖((1+t:ℝ):ℂ)*R.axisPhase z‖
        have ht' : 0<t := ht
        rw [norm_mul,norm_real,Real.norm_of_nonneg (by linarith : 0≤1+t),R.axisPhase_norm,mul_one]
        linarith
      have h₁ := hApp i _ hz₁ w (hq₁.symm ▸ wL) wE
      have h₂ := hApp j _ hz₂ w (hq₂.symm ▸ wL) wE
      obtain ⟨t,ht,ht'⟩ := (h₁.and h₂).exists
      exact disjoint_left.mp (hU hij) ht ht'
  have hSep : b i+(n:ℝ)≤a j+(m:ℝ) := by
    by_contra! h
    have c₁ : a i+(n:ℝ)<b i+(n:ℝ) := by linarith [hPos i]
    have c₂ : a i+(n:ℝ)<b j+(m:ℝ) := hx.1.trans (hxy.trans hy.2)
    have c₃ : a j+(m:ℝ)<b j+(m:ℝ) := by linarith [hPos j]
    have hh : max (a i+(n:ℝ)) (a j+(m:ℝ))<min (b i+(n:ℝ)) (b j+(m:ℝ)) :=
      lt_min (max_lt c₁ h) (max_lt c₂ c₃)
    exact (not_lt_of_ge (Ioo_disjoint_Ioo.mp hDis)) hh
  have hNe : b i+(n:ℝ)≠a j+(m:ℝ) := by
    intro h
    by_cases hij : i=j
    · subst j
      have hnm : n<m := by
        have hR : (n:ℝ)<(m:ℝ) := by linarith [hPos i]
        exact_mod_cast hR
      have hM : (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m by omega)
      linarith [hShort i]
    · have hEq : R.axisPhase (b i)=R.axisPhase (a j) := by
        rw [←R.axisPhase_period (b i) n,←R.axisPhase_period (a j) m,h]
      exact actual_distinct_fan_tip_phase E hK (fun he=>hij (hp he)) (B i) (A j)
        (by rw [hB,hA,hEq])
  have hSt : b i+(n:ℝ)<a j+(m:ℝ) := lt_of_le_of_ne hSep hNe
  exact ⟨hSt,b i+n,a j+m,⟨hx.2,hSt.trans hy.1⟩,⟨hx.2.trans hSt,hy.1⟩,hSt,
    ⟨i,n,Or.inr rfl⟩,⟨j,m,Or.inl rfl⟩⟩

/-- A fine side-trivial or one-mark hop between nonperiodic material
cannot leave its actual fan or its exact physical lifted interval.
The side/hop hypothesis allows at MOST ONE actual crossed mark;
the two selected genuine bounding marks suffice to contradict it. -/
theorem actual_fan_same_block_of_one_mark {ι : Type*}
    {K : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    (R : ReflectedOrdinaryEnd θ P h)
    (p : ι→ℂ) (hp : Injective p)
    (U : ι→Set ℂ) (hU : Pairwise fun i j=>Disjoint (U i) (U j))
    (a b : ι→ℝ) (hPos : ∀ i,a i<b i) (hShort : ∀ i,b i<a i+1)
    (A B : ∀ i,ActualSimpleAccess K θ (p i))
    (hA : ∀ i,(A i).phase=R.axisPhase (a i))
    (hB : ∀ i,(B i).phase=R.axisPhase (b i))
    (hApp : ∀ i x,x∈Ioo (a i) (b i)→
      ∀ w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (R.axisPhase x))→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→
        ∀ᶠ t in 𝓝[>] (0:ℝ),φ (w t)∈U i)
    {i j : ι} {n m : ℤ} {x y : ℝ}
    (hx : x∈Ioo (a i+n) (b i+n)) (hy : y∈Ioo (a j+m) (b j+m))
    (hOne : ∀ u∈Ioo (min x y) (max x y),u∈fanBoundaryMarks a b→
      ∀ v∈Ioo (min x y) (max x y),v∈fanBoundaryMarks a b→u=v) :
    (i,n)=(j,m) := by
  by_contra hn
  rcases lt_trichotomy x y with h|he|h
  · obtain ⟨_,u,v,hu,hv,huv,huM,hvM⟩ := actual_distinct_fan_blocks_cross_two_marks
      E hK R p hp U hU a b hPos hShort A B hA hB hApp hn hx hy h
    exact huv.ne (hOne u (by simpa [min_eq_left h.le,max_eq_right h.le] using hu) huM
      v (by simpa [min_eq_left h.le,max_eq_right h.le] using hv) hvM)
  · subst y
    let w := (x+min (b i+(n:ℝ)) (b j+(m:ℝ)))/2
    have hxM := lt_min hx.2 hy.2
    have hw : x<w := by dsimp [w];linarith
    have hw' : w∈Ioo (a j+(m:ℝ)) (b j+(m:ℝ)) := ⟨hy.1.trans hw,by
      dsimp [w];linarith [min_le_right (b i+(n:ℝ)) (b j+(m:ℝ))]⟩
    have hh := (actual_distinct_fan_blocks_cross_two_marks
      E hK R p hp U hU a b hPos hShort A B hA hB hApp hn hx hw' hw).1
    linarith [hx.2,hy.1]
  · obtain ⟨_,u,v,hu,hv,huv,huM,hvM⟩ := actual_distinct_fan_blocks_cross_two_marks
      E hK R p hp U hU a b hPos hShort A B hA hB hApp (fun he=>hn he.symm) hy hx h
    exact huv.ne (hOne u (by simpa [min_eq_right h.le,max_eq_left h.le] using hu) huM
      v (by simpa [min_eq_right h.le,max_eq_left h.le] using hv) hvM)

end GeneralMultibrot.CanonicalFullContinuum
