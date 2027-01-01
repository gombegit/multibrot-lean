/- Reconstructed AL9.1--9.2 literal measure allocation among
actual horizontal rectangle classes and actual star groups.
The outer loss must come from the measured physical S4/S2 test,
not an abstract postulated inner weight. Same original μ=lm D.X. -/
module
public import GeneralMultibrot.ActualALStarSelectionScalar
public import GeneralMultibrot.ActualALFullMeasuredLiftFlow
public import GeneralMultibrot.CanonicalActualALHorizontalMass
public import GeneralMultibrot.CanonicalActualThresholdGoodMass
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical ENNReal BigOperators
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualALHorizontalMass GeneralMultibrot.FoliatedRectangleFlow.Flow
open GeneralMultibrot.ActualALStarSelectionScalar
namespace GeneralMultibrot.ActualALMeasuredStarSelection
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p m:ℕ}{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)

def horizontalLeaves:Set (Fin m×ℝ):={ell|innerHorizontal a ell.1∧ell∈Lv D.X}
variable {a}
def starLeaves(J:Finset (Fin m)):Set (Fin m×ℝ):={ell|ell.1∈J∧ell∈Lv D.X}
def starWeight(J:Finset (Fin m)):ℝ:=∑k∈J,D.X k
variable (a)

theorem actual_star_leaves_meas(J:Finset (Fin m)):MeasurableSet (starLeaves D J):=
  (actual_diagram_selected_leaf_mass a D J).1

theorem actual_star_leaves_mass(J:Finset (Fin m)):
    (lm D.X).real (starLeaves D J)=starWeight D J:=
  (actual_diagram_selected_leaf_mass a D J).2

theorem actual_horizontal_mass_degree {d:ℕ}(hd:2≤d){K:ℝ}(hK:0<K)
    (hp:8*d≤p)(hLarge:424*(d:ℝ)≤K)
    (hInner:∀i:Fin p,K/(d:ℝ)≤1/h (some i))
    (hOuter:1/h none≤K)
    (hInc:∀i,∑k,incid a k i*D.X k≤1/h i)
    (hErr:∑i,(1/h i-∑k,incid a k i*D.X k)≤53*p):
    MeasurableSet (horizontalLeaves a D)∧(p:ℝ)*K/(4*(d:ℝ))≤(lm D.X).real (horizontalLeaves a D):=by
  have hD:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hV:∑k∈Finset.univ.filter (innerVertical a),D.X k≤K:=
    (actual_vertical_le_outer a D Finset.univ).trans ((hInc none).trans hOuter)
  have hI:∀i:Fin p,(2*K/(d:ℝ))/2≤1/h (some i):=fun i=>by rw [show 2*K/(d:ℝ)/2=K/(d:ℝ) by ring];exact hInner i
  obtain ⟨hm,hMass⟩:=actual_horizontal_mass_lower a D Finset.univ hInc hErr hI hV
  have hEq:horizontalLeaves a D={ell:Fin m×ℝ|ell.1∈(Finset.univ:Finset (Fin m))∧innerHorizontal a ell.1∧ell∈Lv D.X}:=by ext ell;simp[horizontalLeaves]
  rw[←hEq] at hm hMass
  have hpR:8*(d:ℝ)≤p:=by exact_mod_cast hp
  have hA:K/2≤(p:ℝ)*K/(16*(d:ℝ)):=by
    apply (le_div_iff₀ (by positivity:0<16*(d:ℝ))).2
    nlinarith[mul_le_mul_of_nonneg_right hpR hK.le]
  have hB:53*(p:ℝ)/2≤(p:ℝ)*K/(16*(d:ℝ)):=by
    apply (le_div_iff₀ (by positivity:0<16*(d:ℝ))).2
    nlinarith[mul_le_mul_of_nonneg_left hLarge (show 0≤(p:ℝ) by positivity)]
  refine ⟨hm,?_⟩
  have he:(p:ℝ)*(2*K/(d:ℝ))/4=(p:ℝ)*K/(2*(d:ℝ)):=by ring
  rw[he] at hMass
  have hBound : (p:ℝ)*K/(4*(d:ℝ)) + (p:ℝ)*K/(16*(d:ℝ)) + (p:ℝ)*K/(16*(d:ℝ)) ≤ (p:ℝ)*K/(2*(d:ℝ)) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (p:ℝ) by positivity) hK.le]
  unfold Measure.real
  linarith only [hA,hB,hBound,hMass]

/-- Finite union outer-mass inequality for the actual original
transverse measure; no measurability of the families is needed. -/
theorem actual_finite_outer_mass {I:Type}[Fintype I](E:I→Set (Fin m×ℝ)):
    (lm D.X).real (⋃i,E i)≤∑i,(lm D.X).real (E i):=by
  have hFin:(∑i,(lm D.X) (E i))≠⊤:=ENNReal.sum_ne_top.2 fun i _=>measure_ne_top (lm D.X) (E i)
  have h:(lm D.X) (⋃i,E i)≤∑i,(lm D.X) (E i):=by simpa only[tsum_fintype] using measure_iUnion_le E
  have he:=ENNReal.toReal_mono hFin h
  rwa[ENNReal.toReal_sum (fun i _=>measure_ne_top (lm D.X) (E i))] at he

/-- Complete star weights of the actual distinct horizontal classes
are at most the complete horizontal mass. This counts each
original class once, not one weight per good path. -/
theorem actual_star_total_weight {n:ℕ}(J:Fin n→Finset (Fin m))
    (hDis:Pairwise (Disjoint on J))
    (hHoriz:∀i k,k∈J i→innerHorizontal a k):
    (∑i,starWeight D (J i))≤(lm D.X).real (horizontalLeaves a D):=by
  classical
  let K:=Finset.univ.biUnion J
  let K₀:=Finset.univ.filter (innerHorizontal a)
  have hK:K⊆K₀:=by
    intro k hk
    obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hHoriz i k hi⟩
  have he:∑i,starWeight D (J i)=starWeight D K:=by
    unfold starWeight K
    exact (Finset.sum_biUnion (fun i _ j _ hne=>hDis hne)).symm
  have hE:starLeaves D K₀=horizontalLeaves a D:=by ext ell;simp[starLeaves,horizontalLeaves,K₀]
  rw[←hE,actual_star_leaves_mass a D K₀,he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hK (fun k _ _=>D.rect.nonneg k)

/-- Physical measured star allocation. The input G is the
SAME original horizontal good family from the escaping/light/cusp
exclusions. The outer set is its actual outer-star portion. The geometry
supplies the assignment to true stars, not scalar weights. -/
theorem actual_select_unspoiled_star {n:ℕ}(J:Fin n→Finset (Fin m))
    (hDis:Pairwise (Disjoint on J))(hHoriz:∀i k,k∈J i→innerHorizontal a k)
    (hn:n≤p)(hp:0<p){G outer:Set (Fin m×ℝ)}
    (hG:G⊆horizontalLeaves a D)
    (hRoute:G⊆outer∪⋃i,starLeaves D (J i))
    {K a₀ «λ»:ℝ}(hK:0<K)(ha:0<a₀)(hLambdaArg:0<«λ»)
    (hLarge:2*a₀*(p:ℝ)*K≤(lm D.X).real G-(lm D.X).real outer)
    (hLoss:(lm D.X).real (horizontalLeaves a D)-(lm D.X).real G+(lm D.X).real outer≤«λ»*a₀*(p:ℝ)*K/2):
    ∃i:Fin n,a₀*K≤starWeight D (J i)∧
      starWeight D (J i)-(lm D.X).real (G∩starLeaves D (J i))≤«λ»*starWeight D (J i):=by
  let W:=fun i=>starWeight D (J i)
  let G₁:=fun i=>(lm D.X).real (G∩starLeaves D (J i))
  have hW:∀i,0≤G₁ i∧G₁ i≤W i:=by
    intro i
    exact ⟨ENNReal.toReal_nonneg,(measureReal_mono inter_subset_right (measure_ne_top (lm D.X) _)).trans_eq
      (actual_star_leaves_mass a D (J i))⟩
  have hCover:G⊆outer∪⋃i,G∩starLeaves D (J i):=by
    intro ell h
    rcases hRoute h with ho|hs
    · exact Or.inl ho
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hs
      exact Or.inr (mem_iUnion.2 ⟨i,h,hi⟩)
  have hh:=Flow.actual_real_mass_cover (μ:=(lm D.X)) hCover
  have hm:=actual_finite_outer_mass a D (fun i=>G∩starLeaves D (J i))
  have hGSum:(lm D.X).real G-(lm D.X).real outer≤∑i,G₁ i:=by
    dsimp only [G₁]
    unfold Measure.real at hm ⊢
    linarith only [hm,hh]
  have hSub:∑i,G₁ i≤∑i,W i:=Finset.sum_le_sum fun i _=>(hW i).2
  have hTot:=actual_star_total_weight a D J hDis hHoriz
  apply actual_choose_unspoiled_index hp hn hK ha hLambdaArg W G₁ hW (hLarge.trans (hGSum.trans hSub))
  rw[Finset.sum_sub_distrib]
  linarith

/-- Any one rectangle inherits the whole star's measure deficit,
even if the retained good family is not measurable. No complement
mass equality is used. -/
theorem actual_one_class_deficit(J:Finset (Fin m))(k:Fin m)(hk:k∈J)
    {G:Set (Fin m×ℝ)}:
    D.X k-(lm D.X).real (G∩starLeaves D {k})≤starWeight D J-(lm D.X).real (G∩starLeaves D J):=by
  let A:=G∩starLeaves D {k}
  let B:=starLeaves D (J.erase k)
  have hCover:G∩starLeaves D J⊆A∪B:=by
    intro ell he
    by_cases hk':ell.1=k
    · exact Or.inl ⟨he.1,by simpa[starLeaves,hk'] using he.2.2⟩
    · exact Or.inr ⟨Finset.mem_erase.2 ⟨hk',he.2.1⟩,he.2.2⟩
  have h:=Flow.actual_real_mass_cover (μ:=(lm D.X)) hCover
  have hB:=actual_star_leaves_mass a D (J.erase k)
  have hW:starWeight D (J.erase k)+D.X k=starWeight D J:=by
    unfold starWeight
    exact Finset.sum_erase_add _ _ hk
  dsimp[A,B] at h
  unfold Measure.real at hB ⊢
  linarith


/-- A group of genuine classes inherits the whole chosen star
deficit, by the actual removed full rectangle mass. -/
theorem actual_subset_class_deficit(J K:Finset (Fin m))(hK:K⊆J)
    {G:Set (Fin m×ℝ)}:
    starWeight D K-(lm D.X).real (G∩starLeaves D K)≤starWeight D J-(lm D.X).real (G∩starLeaves D J):=by
  have hCover:G∩starLeaves D J⊆(G∩starLeaves D K)∪starLeaves D (J\K):=by
    intro ell he
    by_cases hk:ell.1∈K
    · exact Or.inl ⟨he.1,hk,he.2.2⟩
    · exact Or.inr ⟨Finset.mem_sdiff.2 ⟨he.2.1,hk⟩,he.2.2⟩
  have h:=Flow.actual_real_mass_cover (μ:=(lm D.X)) hCover
  have hB:=actual_star_leaves_mass a D (J\K)
  have hW:starWeight D (J\K)+starWeight D K=starWeight D J:=by
    unfold starWeight
    exact Finset.sum_sdiff hK
  unfold Measure.real at hB ⊢
  linarith

end GeneralMultibrot.ActualALMeasuredStarSelection
