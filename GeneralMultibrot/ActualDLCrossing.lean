/-
Private general-degree Multibrot. Exact compact-time DL crossing and
the genuine simple projected arc's winding bound (DL-waves §§1,3).
Crossing uses all excursions, even infinitely many, by extremal first
and last hitting times in a relatively closed physical preimage. The
winding bound uses actual alternating upper-half-plane crosscuts.
The topological proof of crossing' adapts Kurik, MLC/WvG.lean at
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
-/
module
public import GeneralMultibrot.CanonicalAlternatingCrosscuts
public import GeneralMultibrot.ActualDLFarDyadic

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal (alternating_halfplane_crosscuts)
open GeneralMultibrot.ActualDLFarDyadic
open GeneralMultibrot.ActualDLFarArcs (Ipar)
open GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.ActualDLCrossing
set_option maxHeartbeats 1800000

/-- Relatively closed true obstacles: a crossing from opposite
open side labels contains a single excursion with endpoints on
opposite sides and with the entire interior off the obstacle.
No finite crossing count is assumed. -/
theorem actual_closed_side_excursion {X A B Z:Set ℂ}{g:ℝ→ℂ}{s t:ℝ}
    (hst:s<t)(hA:IsOpen A)(hB:IsOpen B)(hAB:Disjoint A B)(hZ:Z⊆A∪B)
    (hZc:IsClosed ((↑) ⁻¹' Z:Set X))(hg:ContinuousOn g (Icc s t))
    (hm:MapsTo g (Icc s t) X)(h₁:g s∈Z∩A)(h₂:g t∈Z∩B):
    ∃s' t',s≤s'∧s'<t'∧t'≤t∧(∀r∈Ioo s' t',g r∉Z)∧g s'∈Z∩A∧g t'∈Z∩B:=by
  obtain ⟨F,hF,hFe⟩:=isClosed_induced_iff.mp hZc
  have hFZ:∀x∈X,(x∈F↔x∈Z):=fun x hx=>Set.ext_iff.mp hFe ⟨x,hx⟩
  have cA(u:ℝ)(hu:u≤t):IsCompact (Icc s u∩g ⁻¹'(F∩Bᶜ)):=
    isCompact_Icc.of_isClosed_subset ((hg.mono (Icc_subset_Icc_right hu)).preimage_isClosed_of_isClosed isClosed_Icc (hF.inter hB.isClosed_compl)) inter_subset_left
  have cB:IsCompact (Icc s t∩g ⁻¹'(F∩Aᶜ)):=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc (hF.inter hA.isClosed_compl)) inter_subset_left
  obtain ⟨t',⟨⟨t1,t2⟩,t3,t4⟩,t5⟩:=cB.exists_isLeast ⟨t,⟨hst.le,le_rfl⟩,(hFZ _ (hm ⟨hst.le,le_rfl⟩)).2 h₂.1,disjoint_right.mp hAB h₂.2⟩
  obtain ⟨s',⟨⟨s1,s2⟩,s3,s4⟩,s5⟩:=(cA t' t2).exists_isGreatest ⟨s,⟨le_rfl,t1⟩,(hFZ _ (hm ⟨le_rfl,hst.le⟩)).2 h₁.1,disjoint_left.mp hAB h₁.2⟩
  have ht:g t'∈Z∩B:=have h:=(hFZ _ (hm ⟨t1,t2⟩)).1 t3;⟨h,(hZ h).resolve_left t4⟩
  have hs:g s'∈Z∩A:=have h:=(hFZ _ (hm ⟨s1,s2.trans t2⟩)).1 s3;⟨h,(hZ h).resolve_right s4⟩
  refine ⟨s',t',s1,lt_of_le_of_ne s2 (fun e=>s4 (e ▸ ht.2)),t2,fun r hr hZr=>?_,hs,ht⟩
  have hrm:r∈Icc s t:=⟨s1.trans hr.1.le,hr.2.le.trans t2⟩
  have hrF:=(hFZ _ (hm hrm)).2 hZr
  rcases hZ hZr with h|h
  · exact absurd (s5 ⟨⟨hrm.1,hr.2.le⟩,hrF,disjoint_left.mp hAB h⟩) hr.1.not_ge
  · exact absurd (t5 ⟨hrm,hrF,disjoint_right.mp hAB h⟩) hr.2.not_ge

/-- A strip lift of an actual simple projected arc can make at
most one turn in the physical covering period. Alternating endpoints
of the lift and its true deck translate would force an interior
intersection; injectivity of the physical arc then gives a zero
deck displacement, a contradiction. -/
theorem actual_simple_projected_arc_span {h D x y:ℝ}(hD:0<D)(hxy:x<y)
    {P:ℂ→ℂ}(deck:∀z∈S h,P (z+(D:ℂ))=P z)
    (α:Path (x:ℂ) (y:ℂ))(hα:∀t∈Ioo (0:I) 1,α t∈S h)
    (hi:InjOn (P∘α) (Ioo (0:I) 1)):y-x≤D:=by
  by_contra! hBig
  have hαi:Injective α:=by
    intro s t he
    by_cases hs0:s=0
    · subst s
      by_cases ht0:t=0
      · exact ht0.symm
      · by_cases ht1:t=1
        · subst t
          rw [α.source,α.target] at he
          exact False.elim (hxy.ne (Complex.ofReal_injective he))
        · have H:=(hα t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),lt_of_le_of_ne t.2.2 ht1⟩).1
          rw [←he,α.source,ofReal_im] at H
          exact False.elim (lt_irrefl _ H)
    · by_cases hs1:s=1
      · subst s
        by_cases ht1:t=1
        · exact ht1.symm
        · by_cases ht0:t=0
          · subst t;rw [α.source,α.target] at he
            exact False.elim (hxy.ne (Complex.ofReal_injective he).symm)
          · have H:=(hα t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),lt_of_le_of_ne t.2.2 ht1⟩).1
            rw [←he,α.target,ofReal_im] at H
            exact False.elim (lt_irrefl _ H)
      · have hs:s∈Ioo (0:I) 1:=⟨lt_of_le_of_ne s.2.1 (Ne.symm hs0),lt_of_le_of_ne s.2.2 hs1⟩
        by_cases ht0:t=0
        · subst t
          have H:=(hα s hs).1;rw [he,α.source,ofReal_im] at H
          exact False.elim (lt_irrefl _ H)
        · by_cases ht1:t=1
          · subst t;have H:=(hα s hs).1;rw [he,α.target,ofReal_im] at H
            exact False.elim (lt_irrefl _ H)
          · have ht:t∈Ioo (0:I) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),lt_of_le_of_ne t.2.2 ht1⟩
            exact hi hs ht (congrArg P he)
  let β:Path ((x+D:ℝ):ℂ) ((y+D:ℝ):ℂ):={
    toContinuousMap:=⟨fun t=>α t+(D:ℂ),α.continuous.add continuous_const⟩
    source':=by simp [α.source]
    target':=by simp [α.target]}
  have hβ:∀t∈Ioo (0:I) 1,0<(β t).im:=by
    intro t ht
    change 0<(α t+(D:ℂ)).im
    simpa using (hα t ht).1
  obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts hxy
    (show x<x+D by linarith) (show x+D<y by linarith)
    (show y+D∉Icc x y from fun H=>by linarith [H.2]) α β hαi
    (fun t ht=>(hα t ht).1) hβ
  change α s=α t+(D:ℂ) at he
  have hP:P (α s)=P (α t):=by rw [he,deck _ (hα t ht)]
  have hst:s=t:=hi hs ht hP
  rw [hst] at he
  have hd:(D:ℂ)=0:=by linear_combination -he
  exact hD.ne' (Complex.ofReal_injective (by simpa using hd))

/-- The actual rotation count estimate with arbitrary real
covering period D and dyadic upper bound on D. This directly makes
the logarithmic loss depend on the local degree, not the total
duration of the global polynomial tower. -/
theorem actual_simple_over_dyadic {h D u v:ℝ}(hD:0<D){P:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (deck:∀z∈S h,P (z+(D:ℂ))=P z)(huv:u<v)(m:ℕ)(hm:D≤2^m)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃x y:ℝ,x≤u∧v≤y∧HasEnds Pd γ x y∧
      ∃α:Path (x:ℂ) (y:ℂ),
        (∀t∈Ioo (0:I) 1,α t∈S h)∧InjOn (P∘α) (Ioo (0:I) 1)):
    width volume Γ≤width volume (nearFamily Pd u v)+6*(m:ℝ≥0∞):=by
  refine (actual_width_mono (Γ:=Γ) (Δ:=overFamily Pd u v m) ?_).trans
    (actual_over_dyadic_width Pd Pn huv m)
  intro γ hγ
  obtain ⟨x,y,hx,hy,hEnds,α,hα,hi⟩:=hΓ γ hγ
  exact ⟨x,y,hx,hy,(actual_simple_projected_arc_span hD (hx.trans_lt (huv.trans_le hy)) deck α hα hi).trans hm,hEnds⟩

end GeneralMultibrot.ActualDLCrossing
