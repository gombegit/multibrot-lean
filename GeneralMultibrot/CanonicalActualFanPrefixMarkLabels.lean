/-
Private general-degree Multibrot AL6.3. An actual periodic-side
access at a point of K away from the attached fan's tip cannot
have a fine ordinary direction INSIDE the marked fan block.
Consequently a fine same-side/hop original gap from periodic
material to that fan must be a hop through precisely one of its
TWO actual bounding rays. Both possible real orientations are
retained; no schematic binary-petal labels.
-/
module
public import GeneralMultibrot.CanonicalActualCoarseTipSide
public import GeneralMultibrot.CanonicalActualHopMarkCount
public import GeneralMultibrot.CanonicalActualFanSectorDisjoint

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000

/-- Actual non-fan periodic contact has ordinary direction outside
all real translates of that physical marked fan's open block. -/
theorem actual_periodic_endpoint_not_fan_block {d:ℕ}(hd:2≤d){c p:ℂ}{A K U M Y:Set ℂ}
    {φ θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair A φ θ)(F:AF Y N P h)(hYA:Y⊆Aᶜ)(R:ReflectedOrdinaryEnd θ P h)
    (B:PhysicalFanInterval hd c A M U (φ:=φ) R p)
    (hClosure:closure U∩K⊆{p})
    {s t:ℂ}(γ:Path s t)(hs:s∈K)(hsNe:s≠p)
    {J L:Set ℝ}(α:ProperIdealPath h 0 0 J L)(hPhys:∀v∈Ioo (0:I) 1,P (α.path v)=γ v):
    ∀n:ℤ,(α.path 0).re∉Ioo (B.lo+n) (B.hi+n):=by
  intro n hBad
  let x:ℝ:=(α.path 0).re-(n:ℝ)
  have hx:x∈Ioo B.lo B.hi:=⟨by dsimp[x];linarith[hBad.1],by dsimp[x];linarith[hBad.2]⟩
  have hPhase:R.axisPhase x=R.axisPhase (α.path 0).re:=by
    rw [←R.axisPhase_period x n,show x+(n:ℝ)=(α.path 0).re by dsimp[x];ring]
  have hL:= (actual_lower_gap_physical_phases R α γ hPhys).1
  let g:ℝ→ℂ:=θ∘γ.extend
  have hg:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)):=by rw [hPhase];exact hL
  have hExt:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),g t∈exterior:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    change θ (γ.extend t)∈exterior
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,←hPhys _ ⟨ht.1,ht.2⟩]
    exact E.theta_maps (hYA (F.maps (α.interior _ ⟨ht.1,ht.2⟩)))
  have hInside:=B.approach x hx g hg hExt
  have hγU:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),γ.extend t∈U:=by
    filter_upwards [hInside,Ioo_mem_nhdsGT one_pos] with t hU ht
    change φ (θ (γ.extend t))∈U at hU
    have hOut:γ.extend t∈Aᶜ:=by
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,←hPhys _ ⟨ht.1,ht.2⟩]
      exact hYA (F.maps (α.interior _ ⟨ht.1,ht.2⟩))
    rwa [E.right _ hOut] at hU
  have hγL:Tendsto γ.extend (𝓝[>] (0:ℝ)) (𝓝 s):=by
    simpa [Path.extend_zero] using ((γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  have hsU:s∈closure U:=isClosed_closure.mem_of_tendsto hγL (hγU.mono fun _ h=>subset_closure h)
  exact hsNe (hClosure ⟨hsU,hs⟩)

/-- Exact periodic-to-fan same-side/hop interval classification.
With one endpoint in a true fan block and the other outside, a
class that crosses at most one fine mark crosses exactly its
left or right bounding mark. Those are the *shared endpoint*
of its two genuine original fine sides, not just coincident
unit-circle phases. -/
theorem actual_fan_prefix_is_boundary_hop {M:Set ℝ}{a b c d l u x y:ℝ}
    (ha:a∈M)(hb:b∈M)(hc:c∈M)(hd:d∈M)(hl:l∈M)(hu:u∈M)
    (hA:Disjoint M (Ioo a b))(hB:Disjoint M (Ioo c d))
    (hx:x∈Ioo a b)(hy:y∈Ioo c d)(hX:x∉Ioo l u)(hY:y∈Ioo l u)
    (hHop:(a=c∧b=d)∨b=c∨d=a):
    (x<l∧b=l∧c=l)∨(u<x∧a=u∧d=u):=by
  have hxm:x∉M:=fun he=>disjoint_left.mp hA he hx
  have hOne:=actual_hop_at_most_one_mark hx hy hA hB hHop
  have hOutside:x<l∨u<x:=by
    rcases lt_trichotomy x l with h|h|h
    · exact Or.inl h
    · exact False.elim (hxm (by rw [h];exact hl))
    · right
      rcases lt_trichotomy x u with h'|h'|h'
      · exact False.elim (hX ⟨h,h'⟩)
      · exact False.elim (hxm (by rw [h'];exact hu))
      · exact h'
  rcases hOutside with h|h
  · have hxy:x<y:=h.trans hY.1
    have hshared:b=c:=by
      rcases hHop with ⟨he₀,he₁⟩|he|he
      · have hL:l∈Ioo a b:=⟨hx.1.trans h,hY.1.trans (he₁.symm ▸ hy.2)⟩
        exact False.elim (disjoint_left.mp hA hl hL)
      · exact he
      · have h':y<x:=hy.2.trans (he ▸ hx.1)
        exact False.elim (hxy.not_gt h')
    have hM:b∈Ioo x y:=⟨hx.2,hshared ▸ hy.1⟩
    have hL:l∈Ioo x y:=⟨h,hY.1⟩
    have he:b=l:=hOne b (by rwa [min_eq_left hxy.le,max_eq_right hxy.le]) hb l
      (by rwa [min_eq_left hxy.le,max_eq_right hxy.le]) hl
    exact Or.inl ⟨h,he,hshared.symm.trans he⟩
  · have hyx:y<x:=hY.2.trans h
    have hshared:d=a:=by
      rcases hHop with ⟨he₀,he₁⟩|he|he
      · have hU:u∈Ioo a b:=⟨(he₀.symm ▸ hy.1).trans hY.2,h.trans hx.2⟩
        exact False.elim (disjoint_left.mp hA hu hU)
      · have h':x<y:=hx.2.trans (he ▸ hy.1)
        exact False.elim (hyx.not_gt h')
      · exact he
    have hM:a∈Ioo y x:=⟨hshared ▸ hy.2,hx.1⟩
    have hU:u∈Ioo y x:=⟨hY.2,h⟩
    have he:a=u:=hOne a (by rwa [min_eq_right hyx.le,max_eq_left hyx.le]) ha u
      (by rwa [min_eq_right hyx.le,max_eq_left hyx.le]) hu
    exact Or.inr ⟨h,he,hshared.trans he⟩

end GeneralMultibrot.CanonicalFullContinuum
