/-
Meromorphic normalizations, finite-distance mark limits, and actual
uniform avoidance of the limiting closed discrete set.
-/
module
public import GeneralMultibrot.OffOneGlobalInverse

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
namespace GeneralMultibrot.UnboundedNearNeutralExtraction
set_option maxHeartbeats 1500000

theorem LocConv.sep_eventually {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι→Set ℂ} {S : Set ℂ} (h : LocConv l A S) {σ : ℝ}
    (hs : ∀ᶠ n in l,∀ x∈A n,∀ y∈A n,x≠y→σ≤‖x-y‖) :
    ∀ x∈S,∀ y∈S,x≠y→σ≤‖x-y‖ := by
  intro x hx y hy hxy
  refine le_of_forall_pos_le_add fun ε hε=>?_
  have hd : 0<‖x-y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  let η := min (ε/2) (‖x-y‖/3)
  have hη : 0<η := by positivity
  obtain ⟨n,hn,hnsep⟩ := ((h (max ‖x‖ ‖y‖) η hη).and hs).exists
  obtain ⟨x',hx',h1⟩ := hn.2 x hx (le_max_left _ _)
  obtain ⟨y',hy',h2⟩ := hn.2 y hy (le_max_right _ _)
  have h3 : ‖x'-y'‖≤‖x'-x‖+‖x-y‖+‖y'-y‖ := by
    calc _=‖(x'-x)+(x-y)-(y'-y)‖ := by congr 1;ring
      _≤_ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h4 : ‖x-y‖≤‖x'-x‖+‖x'-y'‖+‖y'-y‖ := by
    calc _=‖-(x'-x)+(x'-y')+(y'-y)‖ := by congr 1;ring
      _≤_ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) le_rfl)
  have h5 : η≤ε/2 := min_le_left _ _
  have h6 : η≤‖x-y‖/3 := min_le_right _ _
  have h7 := hnsep x' hx' y' hy' fun e=>by subst e;rw [sub_self,norm_zero] at h4;linarith
  linarith

theorem separated_discrete {S : Set ℂ} {σ : ℝ} (hσ : 0<σ)
    (h : ∀ x∈S,∀ y∈S,x≠y→σ≤‖x-y‖) : IsDiscrete S := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨ball x σ,isOpen_ball,?_⟩
  ext y
  constructor
  · rintro ⟨hy,hys⟩
    have hy' := mem_ball_iff_norm.1 hy
    have he : y=x := by by_contra hne;exact (not_lt_of_ge (h y hys x hx hne)) hy'
    exact he
  · intro hy
    have he : y=x := hy
    rw [he]
    exact ⟨mem_ball_self hσ,hx⟩

theorem LocConv.eventually_avoid_closedBall {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι→Set ℂ} {S : Set ℂ} (h : LocConv l A S) (hS : IsClosed S)
    {x : ℂ} {r : ℝ} (hr : closedBall x r⊆Sᶜ) :
    ∀ᶠ n in l,∀ y∈closedBall x r,y∉A n := by
  by_cases hneg : r<0
  · exact Eventually.of_forall fun n y hy=>False.elim ((not_le_of_gt hneg) ((dist_nonneg : 0≤dist y x).trans (mem_closedBall.1 hy)))
  have hr0 : 0≤r := le_of_not_gt hneg
  obtain ⟨δ,hδ,hδS⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open hS.isOpen_compl hr
  rw [cthickening_closedBall hδ.le hr0] at hδS
  filter_upwards [h (‖x‖+r) (δ/2) (by positivity)] with n hn y hy hyA
  have hyR : ‖y‖≤‖x‖+r := by
    have h1 := norm_add_le (y-x) x
    rw [sub_add_cancel] at h1
    have hh : ‖y-x‖≤r := by simpa [dist_eq_norm] using (mem_closedBall.1 hy)
    linarith
  obtain ⟨s,hs,hys⟩ := hn.1 y hyA hyR
  have hds : dist s x≤r+δ := by
    have h1 := dist_triangle s y x
    have h2 : dist s y≤δ/2 := by simpa [dist_eq_norm,norm_sub_rev] using hys
    linarith [mem_closedBall.1 hy]
  exact (hδS (by rw [mem_closedBall];linarith)) hs

/-- The meromorphic extraction is global, even at each residual
pole, because its numerator is genuinely analytic there. -/
theorem PLim.meromorphic_everywhere {ι : Type*} {𝒰 : Ultrafilter ι}
    {κ : ι→Type} [∀ n,Fintype (κ n)] {e : ∀ n,κ n→ℂ} {w : ι→ℂ}
    {a : ∀ n,κ n→ℂ} {P : Set ℂ} {σ : ℝ} {N : ι→ℝ} {q : ℂ→ℂ}
    (L : PLim 𝒰 e w a P σ N q) (hσ : 0<σ) (hP : IsClosed P)
    (hLoc : LocConv (𝒰 : Filter ι) (fun n=>range (e n)) P)
    (i₀ : ∀ n,κ n) :
    ∀ b,MeromorphicAt q b := by
  intro b
  by_cases hb : b∈P
  · obtain ⟨y,hy,hyt⟩ := hLoc.exists_tendsto (fun n=>finite_range _) (fun n=>⟨e n (i₀ n),mem_range_self _⟩) hb
    choose i hi using hy
    have ht : Tendsto (fun n=>e n (i n)) 𝒰 (𝓝 b) := hyt.congr (fun n=>(hi n).symm)
    obtain ⟨h,hd,hq,-,-⟩ := L.pole b hb i ht
    have ha : AnalyticAt ℂ h b := hd.analyticAt (ball_mem_nhds b (by positivity : 0<σ/4))
    have he : q=ᶠ[𝓝[≠] b] (fun x=>(x-b)^(-2:ℤ)*h x) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b (by positivity : 0<σ/4)),self_mem_nhdsWithin] with x hx hne'
      have hneq : x-b≠0 := sub_ne_zero.2 hne'
      rw [zpow_neg,hq x hx hne']
      field_simp
    exact (((MeromorphicAt.id b).sub (.const b b)).zpow (-2) |>.mul ha.meromorphicAt).congr he.symm
  · exact (L.diff.analyticAt (hP.isOpen_compl.mem_nhds hb)).meromorphicAt

end GeneralMultibrot.UnboundedNearNeutralExtraction
