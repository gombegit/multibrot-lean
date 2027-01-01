/- Topological rotation obstruction for the Abel-coordinate arcs.
No Jordan parametrization of the original arcs is required:
the filled hull and exact nonclosed square lift suffice. -/
module

public import GeneralMultibrot.ParabolicFirstReturnAbel
public import GeneralMultibrot.FatouComponentCover
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull
public import GeneralMultibrot.TauCeti.Topology.Frontier

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.ParabolicPeriodTopology
set_option maxHeartbeats 750000

/-- Two disjoint connected compact sets whose filled hulls contain
the same point must be nested on one side. -/
theorem enclosing_sets_nested {K L : Set ℂ}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKc : IsPreconnected K) (hLc : IsPreconnected L)
    (hD : Disjoint K L) {b : ℂ}
    (hbK : b∈filledHull K) (hbL : b∈filledHull L) :
    K⊆filledHull L ∨ L⊆filledHull K := by
  by_contra! h
  have hKout : K⊆(filledHull L)ᶜ := by
    intro x hx hh
    exact h.1 (hKc.subset_filledHull hD ⟨x,hx,hh⟩)
  have hLout : L⊆(filledHull K)ᶜ := by
    intro x hx hh
    exact h.2 (hLc.subset_filledHull hD.symm ⟨x,hx,hh⟩)
  have hbK' : b∉K := fun hb=>hKout hb hbL
  let C := connectedComponentIn Kᶜ b
  have hCo : IsOpen C := hK.isClosed.isOpen_compl.connectedComponentIn
  have hbC : b∈C := mem_connectedComponentIn hbK'
  have hCbd : Bornology.IsBounded C := mem_filledHull_iff.mp hbK
  have hCK : C⊆filledHull K := fun x hx=>(mem_filledHull_iff_of_mem_connectedComponentIn hx).mpr hbK
  have hCD : Disjoint C L := Set.disjoint_left.mpr fun _ hx hy=>hLout hy (hCK hx)
  have hCL : C⊆filledHull L :=
    isPreconnected_connectedComponentIn.subset_filledHull hCD ⟨b,hbC,hbL⟩
  have hcl : closure C⊆filledHull L :=
    closure_minimal hCL hL.isClosed.isClosed_filledHull
  obtain ⟨y,hy⟩ : Cᶜ.Nonempty := nonempty_compl.mpr (fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hCbd))
  obtain ⟨x,hx,hxfr⟩ := (show IsPreconnected (univ : Set ℂ) from isPreconnected_univ).inter_frontier_nonempty
    ⟨b,mem_univ b,hbC⟩ ⟨y,mem_univ y,hy⟩
  have hxK : x∈K := by
    have hh := CutTopology.closure_comp hK.isClosed b hxfr.1
    exact hh.resolve_left fun hxC=>hxfr.2 (hCo.interior_eq.symm ▸ hxC)
  exact hKout hxK (hcl hxfr.1)

/-- Two enclosing compact connected curves having the same maximal
radius cannot be disjoint; nested enclosing sets would mean a
maximal-radius point is in the interior of the common radius disk. -/
theorem enclosing_sets_same_radius_intersect {K L : Set ℂ}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKc : IsPreconnected K) (hLc : IsPreconnected L)
    {R : ℝ} (hR : 0<R)
    (hKR : K⊆closedBall 0 R) (hLR : L⊆closedBall 0 R)
    (hkmax : ∃ x∈K,‖x‖=R) (hlmax : ∃ x∈L,‖x‖=R)
    (hK0 : (0:ℂ)∈filledHull K) (hL0 : (0:ℂ)∈filledHull L) :
    (K∩L).Nonempty := by
  by_contra hnone
  have hD : Disjoint K L := Set.disjoint_iff_inter_eq_empty.mpr
    (Set.not_nonempty_iff_eq_empty.mp hnone)
  have hno {S T : Set ℂ} (hS : IsCompact S) (hT : IsCompact T)
      (hDs : Disjoint S T) (hSR : S⊆closedBall 0 R) (hTR : T⊆closedBall 0 R)
      (hsm : ∃ x∈S,‖x‖=R) (htm : T.Nonempty) : ¬ S⊆filledHull T := by
    intro h
    have hh : filledHull T⊆closedBall 0 R :=
      (filledHull_subset_closedConvexHull htm).trans (closedConvexHull_min hTR (convex_closedBall _ _) isClosed_closedBall)
    obtain ⟨x,hx,hxR⟩ := hsm
    have hi : x∈interior (closedBall 0 R) :=
      interior_maximal (show filledHull T\T⊆closedBall 0 R from sdiff_subset.trans hh)
        hT.isClosed.isOpen_filledHull_sdiff ⟨h hx,Set.disjoint_left.mp hDs hx⟩
    rw [interior_closedBall _ hR.ne',mem_ball_zero_iff,hxR] at hi
    exact lt_irrefl _ hi
  exact (enclosing_sets_nested hK hL hKc hLc hD hK0 hL0).elim
    (hno hK hL hD hKR hLR hkmax (by obtain ⟨x,hx,_⟩ := hlmax; exact ⟨x,hx⟩))
    (hno hL hK hD.symm hLR hKR hlmax (by obtain ⟨x,hx,_⟩ := hkmax; exact ⟨x,hx⟩))

/-- A loop whose continuous square-root lift is not closed surrounds
zero in the actual filled hull sense. -/
theorem nonclosed_square_lift_encloses_zero {a b : ℂ} (p : Path a b)
    (hne : a≠b) (hpow : a^2=b^2) :
    (0:ℂ)∈filledHull (range fun t : unitInterval=>(p t)^2) := by
  let K := range (fun t : unitInterval=>(p t)^2)
  have hK : IsCompact K := isCompact_range (p.continuous.pow 2)
  let V := filledHull K
  have hVbd : Bornology.IsBounded V := isBounded_filledHull.mpr hK.isBounded
  have hrank : (1:Cardinal)<Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hVc : IsPreconnected Vᶜ := (isConnected_compl_filledHull hrank hK.isBounded).isPreconnected
  by_contra h
  have he := power_lift_closed_of_full (d:=2) (by norm_num) hVbd hVc (c:=0) h p hpow
    (fun t=>by rw [add_zero]; exact subset_filledHull ⟨t,rfl⟩)
  exact hne he

/-- A continuous path in Abel coordinates whose endpoint displacement
is a nonzero integer m has an exponential loop. Its unit translation
gives a rotated enclosing loop and therefore intersects it. -/
theorem periodic_arc_rotation_intersection {m : ℕ} (hm : 0<m) {a b : ℂ}
    (γ : Path a b) (hEnd : b=a+(m:ℂ)) :
    ∃ s t : unitInterval,
      Complex.exp (2*Real.pi*Complex.I*γ s/(m:ℂ))=
      Complex.exp (2*Real.pi*Complex.I*(γ t+1)/(m:ℂ)) := by
  let f : unitInterval→ℂ := fun t=>Complex.exp (2*Real.pi*Complex.I*γ t/(m:ℂ))
  let f' : unitInterval→ℂ := fun t=>Complex.exp (2*Real.pi*Complex.I*(γ t+1)/(m:ℂ))
  let K := range f
  let L := range f'
  have hf : Continuous f := by unfold f; fun_prop
  have hf' : Continuous f' := by unfold f'; fun_prop
  have hK : IsCompact K := isCompact_range hf
  have hL : IsCompact L := isCompact_range hf'
  have hKc : IsPreconnected K := isPreconnected_range hf
  have hLc : IsPreconnected L := isPreconnected_range hf'
  have henc (x : ℂ) :
      (0:ℂ)∈filledHull (range fun t : unitInterval=>Complex.exp (2*Real.pi*Complex.I*(γ t+x)/(m:ℂ))) := by
    let p : Path (Complex.exp (Real.pi*Complex.I*(a+x)/(m:ℂ)))
        (Complex.exp (Real.pi*Complex.I*(b+x)/(m:ℂ))) :=
      { toFun := fun t=>Complex.exp (Real.pi*Complex.I*(γ t+x)/(m:ℂ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hπ : Real.pi*Complex.I*(b+x)/(m:ℂ)=Real.pi*Complex.I*(a+x)/(m:ℂ)+Real.pi*Complex.I := by
      rw [hEnd]
      field_simp [show (m:ℂ)≠0 by exact_mod_cast hm.ne']; ring
    have hsign : Complex.exp (Real.pi*Complex.I*(b+x)/(m:ℂ))=
        -Complex.exp (Real.pi*Complex.I*(a+x)/(m:ℂ)) := by
      rw [hπ,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
    have hne : Complex.exp (Real.pi*Complex.I*(a+x)/(m:ℂ))≠
        Complex.exp (Real.pi*Complex.I*(b+x)/(m:ℂ)) := by
      rw [hsign]; intro he; have h := Complex.exp_ne_zero (Real.pi*Complex.I*(a+x)/(m:ℂ))
      apply h; linear_combination he/2
    have hp : (Complex.exp (Real.pi*Complex.I*(a+x)/(m:ℂ)))^2=
        (Complex.exp (Real.pi*Complex.I*(b+x)/(m:ℂ)))^2 := by rw [hsign]; ring
    have h := nonclosed_square_lift_encloses_zero p hne hp
    have he : (fun t : unitInterval=>(p t)^2)=
        fun t=>Complex.exp (2*Real.pi*Complex.I*(γ t+x)/(m:ℂ)) := by
      funext t
      change (Complex.exp (Real.pi*Complex.I*(γ t+x)/(m:ℂ)))^2=_
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    rwa [he] at h
  have hK0 : 0∈filledHull K := by simpa [K,f] using henc 0
  have hL0 : 0∈filledHull L := henc 1
  have hNorm (t : unitInterval) : ‖f' t‖=‖f t‖ := by
    have he : 2*Real.pi*Complex.I*(γ t+1)/(m:ℂ)=
        2*Real.pi*Complex.I*γ t/(m:ℂ)+2*Real.pi*Complex.I/(m:ℂ) := by ring
    dsimp [f,f']
    rw [he,Complex.exp_add,norm_mul,Complex.norm_exp]
    have hre : (2*Real.pi*Complex.I/(m:ℂ) : ℂ).re=0 := by
      rw [← Complex.ofReal_natCast,div_eq_mul_inv,← Complex.ofReal_inv]
      simp [Complex.mul_re]
    have hphase : ‖Complex.exp (2*Real.pi*Complex.I/(m:ℂ))‖=1 := by rw [Complex.norm_exp,hre,Real.exp_zero]
    rw [hphase,mul_one]
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn (range_nonempty _) continuous_norm.continuousOn
  obtain ⟨t,ht⟩ := hx
  let R := ‖x‖
  have hR : 0<R := by dsimp [R]; rw [← ht]; exact norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hKR : K⊆closedBall 0 R := fun v hv=>mem_closedBall_zero_iff.mpr (hmax hv)
  have hLR : L⊆closedBall 0 R := by
    rintro _ ⟨s,rfl⟩
    exact mem_closedBall_zero_iff.mpr ((hNorm s).trans_le (hmax (mem_range_self _)))
  have hLmax : ∃ v∈L,‖v‖=R := ⟨f' t,mem_range_self _,(hNorm t).trans (congrArg norm ht)⟩
  obtain ⟨v,⟨s,hs⟩,⟨t,ht⟩⟩ := enclosing_sets_same_radius_intersect hK hL hKc hLc
    hR hKR hLR ⟨x,⟨t,ht⟩,rfl⟩ hLmax hK0 hL0
  exact ⟨s,t,hs.trans ht.symm⟩

end GeneralMultibrot.ParabolicPeriodTopology
