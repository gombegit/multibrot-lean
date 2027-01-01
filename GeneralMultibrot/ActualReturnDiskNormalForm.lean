/-
The actual proper unicritical return is conjugate between two genuine
Riemann disk charts to a constant rotation times z^d. Properness
comes from actual compact relative preimages, and the exponent is the
actual d-root fiber cardinality, not a topological guess.
-/
module
public import GeneralMultibrot.ProperDiskPower
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ProperDiskPower
open GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualReturnDiskNormalForm
set_option maxHeartbeats 1800000

/-- Actual inverse-forward holomorphic disk coordinates of an open
physical domain, with an explicitly prescribed center. -/
structure DiskCoordinates (U : Set ℂ) (z : ℂ) where
  ψ : ℂ→ℂ
  φ : ℂ→ℂ
  ψd : DifferentiableOn ℂ ψ U
  φd : DifferentiableOn ℂ φ (ball 0 1)
  ψb : BijOn ψ U (ball 0 1)
  φb : BijOn φ (ball 0 1) U
  left : ∀ x∈U,φ (ψ x)=x
  right : ∀ w∈ball (0:ℂ) 1,ψ (φ w)=w
  ψ0 : ψ z=0
  φ0 : φ 0=z

theorem actual_disk_coordinates {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUb : Bornology.IsBounded U)
    (hz : z∈U) : Nonempty (DiskCoordinates U z) := by
  have hUproper : U≠univ := fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)
  obtain ⟨ψ,hψ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hUo hUs hUproper hz
  let φ := Function.invFunOn ψ U
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hψ.differentiableOn hUo hψ.injOn
    rwa [hψ.image_eq] at h
  have hφb : BijOn φ (ball 0 1) U := hψ.bijOn.symm hψ.bijOn.invOn_invFunOn.symm
  have hφ0 : φ 0=z := hψ.injOn (hφb.mapsTo (mem_ball_self one_pos)) hz
    (by rw [hψ.map_base]; exact hψ.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  exact ⟨⟨ψ,φ,hψ.differentiableOn,hφd,hψ.bijOn,hφb,
    hψ.injOn.leftInvOn_invFunOn,hψ.bijOn.surjOn.rightInvOn_invFunOn,hψ.map_base,hφ0⟩⟩

/-- Actual degree-d power normal form in physical Riemann coordinates. -/
theorem actual_little_return_disk_power {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L : LittleReturn d c n)
    (hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc : IsPreconnected L.V) (hVb : Bornology.IsBounded L.V)
    (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L) :
    ∃ C₁ : DiskCoordinates L.U 0,
    ∃ C₂ : DiskCoordinates L.V ((criticalIter d c)^[n] 0),
    ∃ ω : ℂ,‖ω‖=1 ∧ ∀ z∈ball (0:ℂ) 1,
      C₂.ψ ((criticalIter d c)^[n] (C₁.φ z))=ω*z^d := by
  let F := (criticalIter d c)^[n]
  let D := ball (0:ℂ) 1
  have h0U : (0:ℂ)∈L.U := littleFill_subset_U L h0
  have h0V : F 0∈L.V := L.maps h0U
  have hUc : IsPreconnected L.U := by rw [hU]; exact isPreconnected_connectedComponentIn
  have hUb : Bornology.IsBounded L.U := L.compactClosure.isBounded.subset subset_closure
  have hUf : IsPreconnected L.Uᶜ := by
    rw [hU]; exact actual_return_source_full hd L.Vopen hVb hVf
  have hUs := actual_full_target_simplyConnected L.Uopen hUc hUb hUf ⟨0,h0U⟩
  have hVs := actual_full_target_simplyConnected L.Vopen hVc hVb hVf ⟨F 0,h0V⟩
  obtain ⟨C₁⟩ := actual_disk_coordinates L.Uopen hUs hUb h0U
  obtain ⟨C₂⟩ := actual_disk_coordinates L.Vopen hVs hVb h0V
  let g : ℂ→ℂ := fun z=>C₂.ψ (F (C₁.φ z))
  have hF := LittleCycleDynamics.iterate_holo d c n
  have hgD : DifferentiableOn ℂ g D :=
    C₂.ψd.comp (hF.differentiableOn.comp C₁.φd (mapsTo_univ _ _))
      (fun z hz=>L.maps (C₁.φb.mapsTo hz))
  have hgM : MapsTo g D D := fun z hz=>C₂.ψb.mapsTo (L.maps (C₁.φb.mapsTo hz))
  have hg0 : g 0=0 := by dsimp [g]; rw [C₁.φ0,C₂.ψ0]
  have hUnique : ∀ z∈D,g z=0→z=0 := by
    intro z hz hzg
    have he : F (C₁.φ z)=F 0 := C₂.ψb.injOn (L.maps (C₁.φb.mapsTo hz)) h0V
      (hzg.trans C₂.ψ0.symm)
    have hUni := critical_return_fiber_unique hd c hn L.Vopen hVb hVf h0V (hU ▸ hSkip)
    have hφ := hUni (C₁.φ z) (hU ▸ C₁.φb.mapsTo hz) he
    rw [← C₁.right z hz,hφ,C₁.ψ0]
  have hProper : ∀ t∈Ioo (0:ℝ) 1, IsCompact (D∩g ⁻¹' closedBall 0 t) := by
    intro t ht
    let K := C₂.φ '' closedBall 0 t
    have hK : IsCompact K :=
      (isCompact_closedBall _ _).image_of_continuousOn (C₂.φd.continuousOn.mono (closedBall_subset_ball ht.2))
    have hKV : K⊆L.V := by
      rintro _ ⟨z,hz,rfl⟩
      exact C₂.φb.mapsTo (closedBall_subset_ball ht.2 hz)
    let T := L.U∩F ⁻¹' K
    have hT : IsCompact T := return_preimage_compact L hK hKV
    have hTsub : T⊆L.U := inter_subset_left
    have he : C₁.ψ '' T=D∩g ⁻¹' closedBall 0 t := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨C₁.ψb.mapsTo hw.1,?_⟩
        obtain ⟨u,hu,he⟩ := hw.2
        change C₂.ψ (F (C₁.φ (C₁.ψ w)))∈closedBall 0 t
        rw [C₁.left w hw.1,← he,C₂.right u (closedBall_subset_ball ht.2 hu)]
        exact hu
      · rintro ⟨hz,hzg⟩
        refine ⟨C₁.φ z,⟨C₁.φb.mapsTo hz,?_⟩,C₁.right z hz⟩
        refine ⟨g z,hzg,?_⟩
        change C₂.φ (C₂.ψ (F (C₁.φ z)))=F (C₁.φ z)
        exact C₂.left _ (L.maps (C₁.φb.mapsTo hz))
    rw [← he]
    exact hT.image_of_continuousOn (C₁.ψd.continuousOn.mono hTsub)
  obtain ⟨k,hk,ω,hω,hPower⟩ := proper_disk_single_zero_power hgD hgM hg0 hUnique hProper
  -- The actual fiber count identifies the exponent as d.
  let w : ℂ := 1/2
  have hw0 : w≠0 := by norm_num [w]
  have hwD : w∈D := by dsimp [D,w]; norm_num [mem_ball_zero_iff,norm_div]
  let y := C₂.φ w
  have hyV : y∈L.V := C₂.φb.mapsTo hwD
  have hy0 : y≠F 0 := by
    intro he
    apply hw0
    rw [← C₂.right w hwD,show C₂.φ w=F 0 from he,C₂.ψ0]
  have hω0 : ω≠0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  let S := {z : ℂ // z∈D ∧ g z=w}
  let T := {z : ℂ // z∈L.U ∧ F z=y}
  have hMaps (z : S) : F (C₁.φ z)=y := by
    apply C₂.ψb.injOn (L.maps (C₁.φb.mapsTo z.2.1)) hyV
    change g z=C₂.ψ (C₂.φ w)
    rw [z.2.2,C₂.right w hwD]
  let p : S→T := fun z=>⟨C₁.φ z,⟨C₁.φb.mapsTo z.2.1,hMaps z⟩⟩
  have hpinj : Injective p := fun z z' he=>Subtype.ext
    (C₁.φb.injOn z.2.1 z'.2.1 (congrArg Subtype.val he))
  have hpsurj : Surjective p := by
    intro z
    let u : ℂ := C₁.ψ z
    have huD : u∈D := C₁.ψb.mapsTo z.2.1
    have hug : g u=w := by
      change C₂.ψ (F (C₁.φ (C₁.ψ z)))=w
      rw [C₁.left z z.2.1,z.2.2]
      exact C₂.right w hwD
    refine ⟨⟨u,⟨huD,hug⟩⟩,Subtype.ext ?_⟩
    exact C₁.left z z.2.1
  have hST : Nat.card S=Nat.card T := Nat.card_congr (Equiv.ofBijective p ⟨hpinj,hpsurj⟩)
  have hTc : Nat.card T=d := by
    change Nat.card {z : ℂ // z∈L.U∧(criticalIter d c)^[n] z=y}=d
    rw [hU]
    exact critical_return_fiber_natCard hd c hn L.Vopen hVc hVb hVf h0V (hU ▸ hSkip) hyV hy0
  have hEq (z : ℂ) : (z∈D∧g z=w) ↔ z^k=w/ω := by
    constructor
    · rintro ⟨hz,he⟩
      have hh := hPower hz
      rw [he] at hh
      exact (eq_div_iff hω0).mpr (by rw [mul_comm]; exact hh.symm)
    · intro he
      have hnorm : ‖z‖^k=‖w‖ := by
        rw [← norm_pow,he,norm_div,hω,div_one]
      have hz : z∈D := by
        rw [mem_ball_zero_iff]
        by_contra! hh
        have hw1 : ‖w‖<1 := mem_ball_zero_iff.mp hwD
        linarith [one_le_pow₀ hh (n:=k)]
      refine ⟨hz,?_⟩
      rw [hPower hz]
      change ω*z^k=w
      rw [he,mul_comm,div_mul_cancel₀ _ hω0]
  have hSc : Nat.card S=k := (Nat.card_congr (Equiv.subtypeEquivRight hEq)).trans
    (powerFiber_natCard k hk (w/ω) (div_ne_zero hw0 hω0))
  have he : k=d := hSc.symm.trans (hST.trans hTc)
  refine ⟨C₁,C₂,ω,hω,?_⟩
  intro z hz
  exact (hPower hz).trans (congrArg (fun m : ℕ=>ω*z^m) he)

end GeneralMultibrot.ActualReturnDiskNormalForm
