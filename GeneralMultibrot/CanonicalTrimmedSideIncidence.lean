/-
Private general-degree Multibrot. The two ideal endpoint intervals of a
true width-one-trimmed canonical rectangle occupy at most one deck turn.
The argument uses actual central rectangle embedding, actual full
boundary limits and exact integer deck marking, not boundary LC.
-/
module
public import GeneralMultibrot.CanonicalArcBoundaryMark
public import GeneralMultibrot.CanonicalSideWindow

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalQuadIntegral (BoundaryQU boundary_quadMap)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)

/-- Actual central embedding forces an endpoint trim to contain no two
integer translates, for either end and arbitrary correct lift. -/
theorem trimmed_endpoint_translate {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) {a : Arc P h} (R : Rec a)
    (g : ι) {Q : ℂ→ℂ} (qm : MapsTo Q (S (h g)) (S (h a.e)))
    (qi : InjOn Q (S (h g))) (qc : ∀ z∈S (h g),P a.e (Q z)=P g z)
    {p : ℝ→ℝ} {τ : ℝ}
    (lim : ∀ x : ℝ,Tendsto (fun z=>R.Ψ (Q z)) (𝓝[S (h g)] (x:ℂ)) (𝓝 ((p x:ℂ)+τ*I)))
    {x : ℝ} {n : ℤ} (hx : p x∈Ioo 1 (R.W-1)) (hxn : p (x+n)∈Ioo 1 (R.W-1)) : n=0 := by
  let path (v : ℝ) (t : ℝ) : ℂ := (v:ℂ)+(t:ℂ)*I
  have hp : ∀ v : ℝ,Tendsto (path v) (𝓝[>] (0:ℝ)) (𝓝[S (h g)] (v:ℂ)) := fun v=>by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [path] using ((by fun_prop : Continuous (path v)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (H.pos g)] with t ht
      exact ⟨by simpa [path] using ht.1,by simpa [path] using ht.2⟩
  have hr (v : ℝ) : Tendsto (fun t : ℝ=>(R.Ψ (Q (path v t))).re) (𝓝[>] (0:ℝ)) (𝓝 (p v)) := by
    simpa [Function.comp_def] using (continuous_re.continuousAt.tendsto.comp ((lim v).comp (hp v)))
  have e₁ := (hr x).eventually_mem (isOpen_Ioo.mem_nhds hx)
  have e₂ := (hr (x+n)).eventually_mem (isOpen_Ioo.mem_nhds hxn)
  have htEv : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 (h g) := Ioo_mem_nhdsGT (H.pos g)
  obtain ⟨t,ht,h1,h2⟩ := (htEv.and (e₁.and e₂)).exists
  let z := path x t
  let w := path (x+n) t
  have hz : z∈S (h g) := ⟨by simpa [z,path] using ht.1,by simpa [z,path] using ht.2⟩
  have hw : w∈S (h g) := ⟨by simpa [w,path] using ht.1,by simpa [w,path] using ht.2⟩
  have hwz : w=z+n := by dsimp [z,w,path]; push_cast; ring
  have he : P a.e (R.Φ (R.Ψ (Q z)))=P a.e (R.Φ (R.Ψ (Q w))) := by
    rw [R.q.r _ (qm hz),R.q.r _ (qm hw),qc _ hz,qc _ hw,hwz,(H.af g).per hz n]
  have hf := meet_self H R (R.q.m' (qm hz)) (R.q.m' (qm hw)) h1 h2 he
  have hQ : Q z=Q w := by
    have := congrArg R.Φ hf
    rwa [R.q.r _ (qm hz),R.q.r _ (qm hw)] at this
  have hzw := qi hz hw hQ
  rw [hwz] at hzw
  have z0 : (n:ℂ)=0 := by linear_combination -hzw
  exact_mod_cast z0

/-- If a central endpoint coordinate is monotone or antitone, its trimmed
ideal interval has actual diameter at most one original deck period. -/
theorem trimmed_endpoint_diam {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) {a : Arc P h} (R : Rec a)
    (g : ι) {Q : ℂ→ℂ} (qm : MapsTo Q (S (h g)) (S (h a.e)))
    (qi : InjOn Q (S (h g))) (qc : ∀ z∈S (h g),P a.e (Q z)=P g z)
    {p : ℝ→ℝ} {τ : ℝ} (mon : Monotone p ∨ Antitone p)
    (lim : ∀ x : ℝ,Tendsto (fun z=>R.Ψ (Q z)) (𝓝[S (h g)] (x:ℂ)) (𝓝 ((p x:ℂ)+τ*I))) :
    ∀ x y : ℝ,p x∈Ioo 1 (R.W-1)→p y∈Ioo 1 (R.W-1)→|x-y|<1 := by
  have hdir : ∀ x y : ℝ,x≤y→p x∈Ioo 1 (R.W-1)→p y∈Ioo 1 (R.W-1)→y-x<1 := by
    intro x y hxy hx hy
    by_contra! hgap
    have hmx : p (x+1)∈Ioo 1 (R.W-1) := by
      rcases mon with m|m
      · exact ⟨hx.1.trans_le (m (by linarith : x≤x+1)),(m (by linarith : x+1≤y)).trans_lt hy.2⟩
      · exact ⟨hy.1.trans_le (m (by linarith : x+1≤y)),(m (by linarith : x≤x+1)).trans_lt hx.2⟩
    have e := trimmed_endpoint_translate H R g qm qi qc lim (n:=1) hx (by simpa using hmx)
    omega
  intro x y hx hy
  rcases le_total x y with hxy|hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith [hdir x y hxy hx hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hdir y x hxy hy hx

/-- Fully marked canonical flower rectangle, with actual lower/far ideal
coordinate maps, and each central endpoint interval occupying one turn. -/
structure MarkedFlower {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (a : Arc P h) where
  R : Rec a
  lower : ℝ→ℝ
  upper : ℝ→ℝ
  lowerMono : StrictMono lower
  upperAnti : StrictAnti upper
  lowerCont : Continuous lower
  upperCont : Continuous upper
  lowerMaps : MapsTo lower univ (Ioo 0 R.W)
  upperMaps : MapsTo upper univ (Ioo 0 R.W)
  lowerLim : ∀ x : ℝ,Tendsto R.Ψ (𝓝[S (h a.e)] (x:ℂ)) (𝓝 (lower x:ℂ))
  upperLim : ∀ x : ℝ,Tendsto (fun z=>R.Ψ (a.T' z)) (𝓝[S (h a.f)] (x:ℂ)) (𝓝 ((upper x:ℂ)+I))
  lowerTurn : ∀ x y : ℝ,lower x∈Ioo 1 (R.W-1)→lower y∈Ioo 1 (R.W-1)→|x-y|<1
  upperTurn : ∀ x y : ℝ,upper x∈Ioo 1 (R.W-1)→upper y∈Ioo 1 (R.W-1)→|x-y|<1

/-- All marked boundary maps and one-turn bounds are conclusions for an
actual canonical arc between global end covers. -/
theorem exists_marked_flower {ι : Type*} {Y : Set ℂ} {N : ι→Filter ℂ}
    {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h) (a : Arc P h) : Nonempty (MarkedFlower H a) := by
  obtain ⟨lo,hi,hlt,hJ⟩ := H.Jv_Ioo a.L a.N
  obtain ⟨W,Φ,Ψ,p,q,B⟩ := boundary_quadMap (h a.e) lo hi (H.pos _) hlt
  let R : Rec a := ⟨lo,hi,W,Φ,Ψ,hlt,hJ,B.quad⟩
  obtain ⟨r,rc,ra,rm,rl⟩ := actual_far_boundary H a
  have rm' : MapsTo r univ (Ioo lo hi) := fun x hx=>hJ ▸ rm hx
  let u : ℝ→ℝ := q ∘ r
  have uA : StrictAnti u := fun x y hxy=>B.q_mono (rm' (mem_univ _)) (rm' (mem_univ _)) (ra hxy)
  have uL : ∀ x : ℝ,Tendsto (fun z=>R.Ψ (a.T' z)) (𝓝[S (h a.f)] (x:ℂ)) (𝓝 ((u x:ℂ)+I)) :=
    fun x=>(B.q_limit _ (rm' (mem_univ x))).comp (rl x)
  refine ⟨⟨R,p,u,B.p_mono,uA,B.p_cont,B.q_cont.comp rc,B.p_maps,B.q_maps.comp rm',B.p_limit,uL,?_,?_⟩⟩
  · apply trimmed_endpoint_diam H R a.e (Q:=id) (mapsTo_id _) (injOn_id _) (fun _ _=>rfl)
      (τ:=0) (Or.inl B.p_mono.monotone)
    simpa using B.p_limit
  · exact trimmed_endpoint_diam H R a.f a.L.m'
      (fun z hz w hw he=>by rw [← a.L.r _ hz,← a.L.r _ hw,he])
      (a.L.symm.c) (τ:=1) (Or.inr uA.antitone) (by simpa using uL)

end GeneralMultibrot.CanonicalIdeal
