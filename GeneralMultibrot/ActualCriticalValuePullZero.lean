/-
Transfer of an actual compactly nested critical-VALUE phase restriction
to the true critical-point (zero) return. This is the degree-general
counterpart of the pinned Tun.pull_zero step. In particular the original
raw critical value sector need not contain zero.
-/
module
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.ProperExterior

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualMarkedLittleReturn
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot
open Classical
namespace GeneralMultibrot.ActualCriticalValuePullZero

set_option maxHeartbeats 1500000

/-- Pulling back an actual nested critical-value-return restriction by
    the single degree-d map gives a genuine critical-point return.
    Earlier critical orbit avoidance follows from the true univalent
    (n−1)-iterate on the critical value phase, not from a quadratic model.
    The resulting filled sets are identified exactly, including the
    cyclic phase shift of the critical-value-phase sets. -/
theorem actual_pull_zero_return {d n : ℕ} (hd : 2≤d) (c : ℂ) (hn : 0 < n)
    {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (hcv : c∈V)
    (hNest : closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c) ⊆ V)
    (hInj : InjOn ((criticalIter d c)^[n-1])
      (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c))
    (hOrbit : ∀ j : ℕ, (((criticalIter d c)^[n])^[j]) c ∈
      connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c) :
    ∃ L : LittleReturn d c n,
      L.V=(criticalIter d c) ⁻¹' V ∧
      L.U=(criticalIter d c) ⁻¹' connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c ∧
      L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0 ∧
      Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧ (0:ℂ)∈littleFill L ∧
      (∀ z∈L.U, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0) ∧
      let K₁ := {z : ℂ | ∀ j : ℕ, (((criticalIter d c)^[n])^[j]) z ∈
        connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c}
      littleFill L = (criticalIter d c) ⁻¹' K₁ ∧
      (criticalIter d c)^[n-1] '' K₁ = littleFill L ∧
      ∀ i,0 < i → (criticalIter d c)^[i] '' littleFill L =
        (criticalIter d c)^[i-1] '' K₁ := by
  let f := criticalIter d c
  let F := f^[n]
  let G := f^[n-1]
  let U₁ := connectedComponentIn (F ⁻¹' V) c
  let V₀ := f ⁻¹' V
  let U₀ := f ⁻¹' U₁
  have hcU₁ : c∈U₁ := by simpa using hOrbit 0
  have hU₁map : MapsTo F U₁ V := connectedComponentIn_subset _ _
  have hFcv : F c∈V := hU₁map hcU₁
  have h0c : f 0=c := PolynomialCovering.criticalIter_zero (by omega : 0<d) c
  have hf : Continuous f := by dsimp [f]; unfold criticalIter; fun_prop
  have hU₁o : IsOpen U₁ := (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hU₁c : IsPreconnected U₁ := isPreconnected_connectedComponentIn
  have hU₀c : IsPreconnected U₀ := critical_preimage_connected hd c hU₁o hU₁c hcU₁
  have hV₀c : IsPreconnected V₀ := critical_preimage_connected hd c hVo hVc hcv
  have hV₀o : IsOpen V₀ := hVo.preimage hf
  have hV₀b : Bornology.IsBounded V₀ := by
    simpa [V₀,f] using iterate_preimage_bounded hd c 1 hVb
  have h0V : (0:ℂ)∈V₀ := by change f 0∈V; rw [h0c]; exact hcv
  have hV₀comp : connectedComponentIn (f ⁻¹' V) 0=V₀ :=
    subset_antisymm (connectedComponentIn_subset _ _) (hV₀c.subset_connectedComponentIn h0V subset_rfl)
  have hV₀f : IsPreconnected V₀ᶜ := by
    have h := actual_return_source_full (c:=c) (a:=0) (n:=1) hd hVo hVb hVf
    simp only [iterate_one] at h
    rwa [hV₀comp] at h
  have hGim : G '' U₁=V₀ := by
    have he := phase_image_component (i:=n-1) hd c (Nat.sub_le n 1) hVo hVb hFcv
    have hcomp : connectedComponentIn V₀ (G c)=V₀ := by
      refine subset_antisymm (connectedComponentIn_subset _ _) (hV₀c.subset_connectedComponentIn ?_ subset_rfl)
      change f (f^[n-1] c)∈V
      rw [← iterate_succ_apply' f (n-1) c,show (n-1).succ=n by omega]
      exact hFcv
    have he1 : n-(n-1)=1 := by omega
    have he' : G '' U₁ = connectedComponentIn (f^[n-(n-1)] ⁻¹' V) (G c) := he
    rw [he1,iterate_one] at he'
    exact he'.trans hcomp
  have hFcomp (z : ℂ) : G (f z)=F z := by
    change f^[n-1] (f z)=f^[n] z
    rw [← iterate_succ_apply,show (n-1).succ=n by omega]
  have hFcomp' (z : ℂ) : f (G z)=F z := by
    change f (f^[n-1] z)=f^[n] z
    rw [← iterate_succ_apply' f (n-1) z,show (n-1).succ=n by omega]
  have hMap : MapsTo F U₀ V₀ := by
    intro z hz
    rw [← hFcomp,← hGim]
    exact mem_image_of_mem G hz
  have h0U₀ : (0:ℂ)∈U₀ := by change f 0∈U₁; rw [h0c]; exact hcU₁
  have hU₀eq : U₀=connectedComponentIn (F ⁻¹' V₀) 0 := by
    refine subset_antisymm (hU₀c.subset_connectedComponentIn h0U₀ hMap) ?_
    let T := connectedComponentIn (F ⁻¹' V₀) 0
    have h0T : (0:ℂ)∈T := mem_connectedComponentIn (hMap h0U₀)
    have hTc : IsPreconnected T := isPreconnected_connectedComponentIn
    have hImage : f '' T ⊆ F ⁻¹' V := by
      rintro _ ⟨z,hz,rfl⟩
      have hTsub : T⊆F ⁻¹' V₀ := connectedComponentIn_subset _ _
      have h : F z∈V₀ := hTsub hz
      change f (F z)∈V at h
      change f^[n] (f z)∈V
      rw [← iterate_succ_apply f n z,iterate_succ_apply' f n z]
      exact h
    have hsub := (hTc.image _ hf.continuousOn).subset_connectedComponentIn
      (show c∈f '' T by exact ⟨0,h0T,h0c⟩) hImage
    exact fun z hz => hsub (mem_image_of_mem f hz)
  have hNest₀ : closure U₀ ⊆ V₀ := by
    refine (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage hf)).trans ?_
    exact preimage_mono hNest
  have hGder : ∀ z∈U₁, deriv G z ≠ 0 :=
    fun z hz => ProperExterior.deriv_ne_zero_of_injOn hU₁o (iterate_holo d c (n-1)).differentiableOn hInj hz
  have hSkip₀ : ∀ z∈U₀, ∀ i,0 < i → i < n → f^[i] z≠0 := by
    intro z hz i hi hin he
    have hm : (f^[i-1]) (f z)=0 := by
      rw [← iterate_succ_apply,show (i-1).succ=i by omega]
      exact he
    exact hGder (f z) hz ((iterate_deriv_zero_iff hd c (f z) (n-1)).mpr
      ⟨i-1,by omega,hm⟩)
  have hSkipComp : ∀ z∈connectedComponentIn (F ⁻¹' V₀) 0,
      ∀ i,0 < i → i < n → f^[i] z≠0 := hU₀eq ▸ hSkip₀
  let L := returnOfComponent hd c hV₀o hV₀b (hU₀eq ▸ hNest₀) hSkipComp
  have hLU : L.U=U₀ := hU₀eq.symm
  have hcomm (j : ℕ) (z : ℂ) : f (F^[j] z)=F^[j] (f z) :=
    (((Function.Commute.refl f).iterate_right n).iterate_right j).eq z
  have h0L : (0:ℂ)∈littleFill L := by
    intro j
    rw [hLU]
    change f (F^[j] 0)∈U₁
    rw [hcomm,h0c]; exact hOrbit j
  let K₁ : Set ℂ := {z | ∀ j : ℕ,F^[j] z∈U₁}
  have hK : littleFill L=f ⁻¹' K₁ := by
    ext z; constructor
    · intro hz j
      rw [← hcomm]
      have h : F^[j] z∈L.U := hz j
      rwa [hLU] at h
    · intro hz j
      change F^[j] z∈L.U
      rw [hLU]
      change f (F^[j] z)∈U₁
      rw [hcomm]; exact hz j
  have hGK : G '' K₁=littleFill L := by
    rw [hK]
    ext z; constructor
    · rintro ⟨u,hu,rfl⟩
      change f (G u)∈K₁
      rw [hFcomp']
      intro j
      rw [← iterate_succ_apply]
      exact hu _
    · intro hz
      have hzV₀ : z∈V₀ := by
        change f z∈V
        have h : f z∈K₁ := hz
        exact hNest (subset_closure (by simpa using h 0))
      obtain ⟨u,hu,rfl⟩ := hGim.symm ▸ hzV₀
      refine ⟨u,?_,rfl⟩
      intro j
      cases j with
      | zero => simpa using hu
      | succ j =>
        rw [iterate_succ_apply,← hFcomp']
        exact hz j
  have hImage : f '' littleFill L=K₁ := by
    rw [hK]
    exact (PolynomialCovering.criticalIter_surjective d (by omega : 0<d) c).image_preimage _
  refine ⟨L,rfl,hLU,rfl,hV₀b,hV₀f,h0L,(hLU.symm ▸ hSkip₀),hK,hGK,?_⟩
  intro i hi
  change f^[i] '' littleFill L=f^[i-1] '' K₁
  nth_rewrite 1 [← show (i-1).succ=i by omega]
  rw [iterate_succ,image_comp,hImage]

end GeneralMultibrot.ActualCriticalValuePullZero
