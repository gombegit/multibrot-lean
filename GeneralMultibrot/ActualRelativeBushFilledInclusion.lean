/-
Private all-degree Multibrot AL1.1. The central relative inverse bush
and each true shifted compact phase have exactly their earlier marked
intersection. Combine genuine no-extra earlier-bush theorem with the
actual nonproper sewn inclusion, retaining exact marked physical
projection and all earlier obstacle preimages.
-/
module
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualShiftedBushInverseTransport
public import GeneralMultibrot.DynamicalFullness
public import GeneralMultibrot.ActualMarkedPreimageIsolation

@[expose] public section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedBushInverse
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualShiftedBushInverseTransport
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualMarkedPreimageIsolation
noncomputable section
namespace GeneralMultibrot.ActualRelativeBushFilledInclusion
set_option maxHeartbeats 1600000

/-- The physical full exterior of any actual filled chart is connected
as the image of the true round exterior by the actual exterior pair. -/
theorem actual_filled_end_full {Y K:Set ℂ}(A:FilledEnd Y K):IsPreconnected Kᶜ:=by
  have hEq:A.φ '' exterior=Kᶜ:=by
    apply subset_antisymm A.ext.phi_maps.image_subset
    intro z hz
    exact ⟨A.θ z,A.ext.theta_maps hz,A.ext.right z hz⟩
  rw [←hEq]
  exact (exterior_preconnected 1 zero_le_one).image A.φ A.ext.phi_diff.continuousOn

/-- True central bush inclusion between a chosen later filled cap and
a chosen earlier filled cap. The exact whole earlier intersection
is a conclusion of the actual relative inverse family, not assumed. -/
theorem actual_central_relative_bush_filled_inclusion {d n:ℕ}(hd:2≤d){c:ℂ}
    (L:LittleReturn d c n){B Z:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)(hBK:B⊆littleFill L)
    (hBnt:B.Nontrivial)(h0:(0:ℂ)∈B)(hFB:MapsTo ((criticalIter d c)^[n]) B B)
    (hUnique:∀w∈L.U,((criticalIter d c)^[n]) w=((criticalIter d c)^[n]) 0→w=0)
    (hBZ:B⊆Z)(hNo:∀z∈Z\B,((criticalIter d c)^[n]) z∈Z\B)(s t:ℕ)
    {Y Y' V:Set ℂ}(A:FilledEnd Y (relativeBush L B (s+t)))(E:FilledEnd Y' (relativeBush L B s))
    (hVb:IsBounded V)(hKV:relativeBush L B (s+t)⊆V)
    (hY:Y'=V\((((criticalIter d c)^[n])^[s]) ⁻¹'Z))(hYsub:Y⊆Y'):
    Nonempty (NestedInclusion A E):=by
  obtain ⟨hFam,_,_⟩:=actual_relative_bush_family hd L hB hBc hBK h0 hFB hUnique
  have hEarlier:=actual_later_bush_meets_earlier_union_exact hd L hB hBc hBK h0 hFB hUnique hBZ hNo s t
  exact actual_filled_inclusion_from_earlier_intersection A E (hFam s).1 (hFam s).2.1
    (actual_filled_end_full E) (hBnt.mono (hFam s).2.2.1) hKV hY hEarlier hYsub hVb

/-- True shifted-phase bush inclusion. The earlier source component
is the exact compact phase-relative inverse (whose connectedness and
component equality are provided by actual shifted phase transport).
The whole earlier intersection follows from the actual no-return
invariance of the complement, as in the central case. -/
theorem actual_shifted_relative_bush_filled_inclusion {F:ℂ→ℂ}{C B Z:Set ℂ}
    (hF:Continuous F)(hC:IsCompact C)(hB:IsCompact B)(hBC:B⊆C)(hBnt:B.Nontrivial)
    (hFC:MapsTo F C C)(hFB:MapsTo F B B)(hBZ:B⊆Z)(hNo:MapsTo F (Z\B) (Z\B))(s t:ℕ)
    (hConn:IsPreconnected (C∩(F^[s]) ⁻¹'B))
    {Y Y' V:Set ℂ}(A:FilledEnd Y (C∩(F^[s+t]) ⁻¹'B))(E:FilledEnd Y' (C∩(F^[s]) ⁻¹'B))
    (hVb:IsBounded V)(hKV:C∩(F^[s+t]) ⁻¹'B⊆V)
    (hY:Y'=V\((F^[s]) ⁻¹'Z))(hYsub:Y⊆Y'):
    Nonempty (NestedInclusion A E):=by
  have hCap:IsCompact (C∩(F^[s]) ⁻¹'B):=hC.inter_right (hB.isClosed.preimage (hF.iterate s))
  have hSub:B⊆C∩(F^[s]) ⁻¹'B:=fun z hz=>⟨hBC hz,(hFB.iterate s) hz⟩
  have hEarlier:=actual_shifted_earlier_inverse_intersection hFC hFB hBZ hNo s t
  exact actual_filled_inclusion_from_earlier_intersection A E hCap hConn (actual_filled_end_full E)
    (hBnt.mono hSub) hKV hY hEarlier hYsub hVb

/-- Actual full inverse depths of a backward-invariant outer domain
are nested. This statement uses full preimages, not selected components. -/
theorem actual_backward_outer_depth_nested {F:ℂ→ℂ}{V:Set ℂ}(hV:F ⁻¹' V⊆V)(s t:ℕ):
    (F^[s+t]) ⁻¹'V⊆(F^[s]) ⁻¹'V:=by
  have hPre:∀k:ℕ,(F^[k]) ⁻¹'V⊆V:=by
    intro k;induction k with
    | zero=>simp
    | succ k ih=>
      intro z hz
      have hh:F z∈(F^[k]) ⁻¹'V:=by
        change (F^[k]) (F z)∈V
        change (F^[k+1]) z∈V at hz
        rwa [iterate_succ_apply] at hz
      exact hV (ih hh)
  intro z hz
  have hh:(F^[s]) z∈(F^[t]) ⁻¹'V:=by
    change (F^[t]) ((F^[s]) z)∈V
    rw [←iterate_add_apply,Nat.add_comm]
    exact hz
  exact hPre t hh

/-- The actual punctured exterior domains shrink by full inverse depth
whenever the exact entire old obstacle union is forward invariant. -/
theorem actual_punctured_outer_depth_nested {F:ℂ→ℂ}{V Z:Set ℂ}
    (hV:F ⁻¹'V⊆V)(hZ:MapsTo F Z Z)(s t:ℕ):
    (F^[s+t]) ⁻¹'(V\Z)⊆(F^[s]) ⁻¹'(V\Z):=by
  intro z hz
  refine ⟨actual_backward_outer_depth_nested hV s t hz.1,?_⟩
  intro hzZ
  have hh: (F^[t]) ((F^[s]) z)∈Z:=(hZ.iterate t) hzZ
  rw [←iterate_add_apply,Nat.add_comm] at hh
  exact hz.2 hh

/-- Central true relative bush inclusion at ANY pair of inverse depths
of the SAME backward-invariant physical outer neighborhood. The later
whole punctured domain is inside the earlier one, the later whole
compact cap inside the earlier outer domain, and the only earlier
marked subset it meets is its distinguished earlier bush. -/
theorem actual_central_same_outer_filled_inclusion {d n:ℕ}(hd:2≤d){c:ℂ}
    (L:LittleReturn d c n){B Z V:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)(hBK:B⊆littleFill L)
    (hBnt:B.Nontrivial)(h0:(0:ℂ)∈B)(hFB:MapsTo ((criticalIter d c)^[n]) B B)
    (hUnique:∀w∈L.U,((criticalIter d c)^[n]) w=((criticalIter d c)^[n]) 0→w=0)
    (hBZ:B⊆Z)(hNo:∀z∈Z\B,((criticalIter d c)^[n]) z∈Z\B)
    (hZV:Z⊆V)(hVb:IsBounded V)(hV:((criticalIter d c)^[n]) ⁻¹'V⊆V)(s t:ℕ)
    (A:FilledEnd ((((criticalIter d c)^[n])^[s+t]) ⁻¹'(V\Z)) (relativeBush L B (s+t)))
    (E:FilledEnd ((((criticalIter d c)^[n])^[s]) ⁻¹'(V\Z)) (relativeBush L B s)):
    Nonempty (NestedInclusion A E):=by
  let F:=((criticalIter d c)^[n])
  have hZ:MapsTo F Z Z:=by
    intro z hz
    by_cases hBz:z∈B
    · exact hBZ (hFB hBz)
    · exact (hNo z ⟨hz,hBz⟩).1
  have hKV:relativeBush L B (s+t)⊆(F^[s]) ⁻¹'V:=by
    intro z hz
    apply actual_backward_outer_depth_nested hV s t
    exact hZV (hBZ ((relativeBush_eq_prefix L B (s+t) ▸ hz).2))
  have hVsb:IsBounded ((F^[s]) ⁻¹'V):=by
    dsimp [F]
    rw [←iterate_mul]
    exact iterate_preimage_bounded hd c (n*s) hVb
  exact actual_central_relative_bush_filled_inclusion hd L hB hBc hBK hBnt h0 hFB hUnique hBZ hNo s t
    A E hVsb hKV rfl (actual_punctured_outer_depth_nested hV hZ s t)

/-- The actual shifted positive phase has the same all-depth genuine
filled inclusion in one backward-invariant outer domain. Once the true
phase-relative inverse component is connected, no extra arbitrary
containment or earlier-hole exclusion hypothesis is left. -/
theorem actual_shifted_same_outer_filled_inclusion {d n:ℕ}(hd:2≤d){c:ℂ}
    {F:ℂ→ℂ}(hF:F=(criticalIter d c)^[n]){C B Z V:Set ℂ}
    (hC:IsCompact C)(hB:IsCompact B)(hBC:B⊆C)(hBnt:B.Nontrivial)
    (hFC:MapsTo F C C)(hFB:MapsTo F B B)(hBZ:B⊆Z)(hNo:MapsTo F (Z\B) (Z\B))
    (hZV:Z⊆V)(hVb:IsBounded V)(hV:F ⁻¹'V⊆V)(s t:ℕ)
    (hConn:IsPreconnected (C∩(F^[s]) ⁻¹'B))
    (A:FilledEnd ((F^[s+t]) ⁻¹'(V\Z)) (C∩(F^[s+t]) ⁻¹'B))
    (E:FilledEnd ((F^[s]) ⁻¹'(V\Z)) (C∩(F^[s]) ⁻¹'B)):
    Nonempty (NestedInclusion A E):=by
  have hZ:MapsTo F Z Z:=by
    intro z hz
    by_cases hBz:z∈B
    · exact hBZ (hFB hBz)
    · exact (hNo ⟨hz,hBz⟩).1
  have hKV:C∩(F^[s+t]) ⁻¹'B⊆(F^[s]) ⁻¹'V:=fun z hz=>
    actual_backward_outer_depth_nested hV s t (hZV (hBZ hz.2))
  have hVsb:IsBounded ((F^[s]) ⁻¹'V):=by
    rw [hF,←iterate_mul]
    exact iterate_preimage_bounded hd c (n*s) hVb
  have hFc:Continuous F:=by rw [hF];exact return_continuous d c n
  exact actual_shifted_relative_bush_filled_inclusion hFc hC hB hBC hBnt hFC hFB hBZ hNo s t hConn
    A E hVsb hKV rfl (actual_punctured_outer_depth_nested hV hZ s t)

end GeneralMultibrot.ActualRelativeBushFilledInclusion
