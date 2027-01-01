/- KL actual terminal-family overlap across DIFFERENT harmonic target
annulus systems. Four true closed flanks, disjoint physically, suffice.
For same roof an overlap forces the same column; for first columns
the physical common outer island forces the roof match. Equal full
height then forces the same actual terminal target. -/
module
public import GeneralMultibrot.ActualBdlFirstOrientation
public import GeneralMultibrot.ActualRimRouteClassMeasurable

@[expose] public section
noncomputable section
open Set Function
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualBdlMatchedSide GeneralMultibrot.ActualBdlFirstOrientation
open GeneralMultibrot.ActualBigFullRouteMatching GeneralMultibrot.ActualRimRouteClassMeasurable
namespace GeneralMultibrot.ActualMatchedRouteOverlap
set_option maxHeartbeats 10000000

variable {Isl Λ Λ':Type} {A:Arch ℂ Isl}

structure ActualFlankedRoute (Z:Sys A Λ) (B:Rim A) (R J:Isl) (k:ℕ) (f g₁ g₂:Λ):Prop where
  pos:1≤k
  flank : ∀ (i:ℕ), 1 ≤ i → i ≤ k → Z.Fl B i f g₁ g₂
  start₁:Z.v g₁ 0=some R
  start₂:Z.v g₂ 0=some R
  target₁:Z.v g₁ (Z.M g₁ k)=some J
  target₂:Z.v g₂ (Z.M g₂ k)=some J

def SeparatedFlanks (Z:Sys A Λ) (W:Sys A Λ') (g₁ g₂:Λ) (h₁ h₂:Λ'):Prop:=
  ∀g∈({g₁,g₂}:Set Λ),∀h∈({h₁,h₂}:Set Λ'),∀t∈Z.dom g,∀u∈W.dom h,Z.γ g t≠W.γ h u

theorem separated_flanks_symm {Z:Sys A Λ} {W:Sys A Λ'} {g₁ g₂:Λ} {h₁ h₂:Λ'}
    (hs:SeparatedFlanks Z W g₁ g₂ h₁ h₂):SeparatedFlanks W Z h₁ h₂ g₁ g₂:=
  fun h hh g hg u hu t ht=>Ne.symm (hs g hg h hh t ht u hu)

/-- Literal prefix arcs of two physically disjoint flanks cannot
intersect, even if their actual first-hit indices differ. -/
theorem actual_avoid_reference_prefixes {Z:Sys A Λ} {W:Sys A Λ'} {B:Rim A}
    {R J:Isl} {k:ℕ} {f g₁ g₂:Λ} {h₁ h₂ x:Λ'}
    (D:ActualFlankedRoute Z B R J k f g₁ g₂) (hs:SeparatedFlanks Z W g₁ g₂ h₁ h₂)
    (hx:x∈({h₁,h₂}:Set Λ')) {l:ℕ} (hl:1≤l) (hH:W.Hits x l):
    ∀ (i:ℕ), 1 ≤ i → i ≤ k → ∀ t ∈ Icc (W.c x 0) (W.d x (W.M x l-1)),
      W.γ x t∉sid (Z.pre g₁ i) (Z.pre g₂ i):=by
  intro i hi hik t ht hBad
  have hT:t∈W.dom x:=W.sub x l hl hH ht
  have F:=D.flank i hi hik
  rcases hBad with ⟨s,he⟩|⟨s,he⟩
  · have hHit:Z.Hits g₁ i:=(F.1 i hi le_rfl).1
    have hu:=cut_mem (hHit.wk hi).c0_lt.le s
    exact hs g₁ (by simp) x hx _ (Z.sub g₁ i hi hHit hu) t hT he
  · have hHit:Z.Hits g₂ i:=(F.1 i hi le_rfl).2.1
    have hu:=cut_mem (hHit.wk hi).c0_lt.le s
    exact hs g₂ (by simp) x hx _ (Z.sub g₂ i hi hHit hu) t hT he

private theorem actual_flank_start_target {Z:Sys A Λ} {B:Rim A} {R J:Isl} {k:ℕ} {f g₁ g₂:Λ}
    (D:ActualFlankedRoute Z B R J k f g₁ g₂) {x:Λ}(hx:x∈({g₁,g₂}:Set Λ)):
    Z.v x 0=some R∧Z.Hits x k∧Z.v x (Z.M x k)=some J:=by
  have F:=D.flank k D.pos le_rfl
  rcases hx with h|h
  · subst x;exact ⟨D.start₁,(F.1 k D.pos le_rfl).1,D.target₁⟩
  · have e:x=g₂:=by simpa using h
    subst x;exact ⟨D.start₂,(F.1 k D.pos le_rfl).2.1,D.target₂⟩

/-- One-direction exact matched-side consequence. From a contained
other-system terminal rail, matched roof implies column equality and
equal full heights imply equality of genuine final target labels. -/
theorem actual_matched_side_full_targets {Z:Sys A Λ} {W:Sys A Λ'} {B C:Rim A}
    {R J J':Isl} {k l:ℕ} {f g₁ g₂:Λ} {f' h₁ h₂ x:Λ'}
    (D:ActualFlankedRoute Z B R J k f g₁ g₂)
    (D':ActualFlankedRoute W C R J' l f' h₁ h₂)
    (hs:SeparatedFlanks Z W g₁ g₂ h₁ h₂) (hx:x∈({h₁,h₂}:Set Λ'))
    {i j:ℕ} (hi:1≤ i) (hik:i≤k) (hj:1≤j) (hjl:j≤l)
    {I:ℕ→Isl} {Φ:ℕ→unitInterval×unitInterval→ℂ}
    {R':Isl} {bas':Set ℂ} {a' b':unitInterval→ℂ} {Ψ:unitInterval×unitInterval→ℂ}
    (G:Bdl A i R I (Z.bas B g₁ g₂) (fun v=>Z.rof B v g₁ g₂) (Z.pre g₁) (Z.pre g₂) Φ R' bas' a' b' Ψ)
    (hI:Z.v g₁ (Z.M g₁ i)=some (I i)) (hRoof:W.v x (W.M x j)=Z.v g₁ (Z.M g₁ i))
    (hRange:range (W.term x j)⊆Hf Ψ):
    i=j∧(k=l→J=J'):=by
  have hX:=actual_flank_start_target D' hx
  have hH:W.Hits x j:=hX.2.1.mono hjl
  have hSide:=actual_avoid_reference_prefixes D hs hx hj hH
  obtain ⟨he,hBas⟩:=actual_bdl_matched_side_rank G hi hj hH.ex (hH.wk hj) hX.1
    (hRoof.trans hI) (fun n hn hni=>hSide n hn (hni.trans hik)) hRange
  refine ⟨he,?_⟩
  intro hkl
  have F:=D.flank k D.pos le_rfl
  obtain ⟨R0,I0,Φ0,R0',bas0,a0,b0,Ψ0,G0,hR0,hI0,_,_,_⟩:=
    Sys.exists_bdl (Z:=Z) (B:=B) rectFact_checked actual_plane_cov D.pos F.1 (F.2.1.trans F.2.2.1.symm)
      F.2.1.2.1 (F.2.1.v_eq D.pos).symm F.2.2.2.1 F.2.2.2.2.1 F.2.2.2.2.2
  have eR:R0=R:=Option.some.inj (hR0.symm.trans D.start₁)
  subst R0
  have hK:W.Hits x k:=by simpa [hkl] using hX.2.1
  have hAvoid:=actual_avoid_reference_prefixes D hs hx D.pos hK
  obtain ⟨hLast,_⟩:=actual_equal_rank_full_route_match G0.big D.pos (hK.wk D.pos) hX.1 hBas
    hAvoid (card_hit hK.ex) rfl
  have he₁:J=I0 k:=Option.some.inj (D.target₁.symm.trans (hI0 k D.pos le_rfl))
  have hT:W.v x (W.M x k)=some J':=by simpa [hkl] using hX.2.2
  have he₂:J'=I0 k:=Option.some.inj (hT.symm.trans hLast)
  exact he₁.trans he₂.symm


/-- Prefix labels of the two flanks at each actual first-hit column
are identical by their genuine terminal class relation. -/
theorem actual_flank_label_eq {Z:Sys A Λ} {B:Rim A} {R J:Isl} {k:ℕ} {f g₁ g₂ x:Λ}
    (D:ActualFlankedRoute Z B R J k f g₁ g₂) (hx:x∈({g₁,g₂}:Set Λ))
    {i:ℕ}(hi:1≤ i)(hik:i≤k):Z.v x (Z.M x i)=Z.v g₁ (Z.M g₁ i):=by
  have F:=D.flank i hi hik
  rcases hx with h|h
  · subst x;rfl
  · have e:x=g₂:=by simpa using h
    subst x
    exact (F.2.2.1.v_eq hi).trans (F.2.1.v_eq hi).symm

/-- One-way contained terminal rail with either guaranteed matching
roof or two actual first columns. The latter's roof is deduced from
the first-column physical common outer base. -/
theorem actual_contained_side_match {Z:Sys A Λ} {W:Sys A Λ'} {B C:Rim A}
    {R J J':Isl} {k l:ℕ} {f g₁ g₂:Λ} {f' h₁ h₂ x:Λ'}
    (D:ActualFlankedRoute Z B R J k f g₁ g₂)
    (D':ActualFlankedRoute W C R J' l f' h₁ h₂)
    (hs:SeparatedFlanks Z W g₁ g₂ h₁ h₂) (hx:x∈({h₁,h₂}:Set Λ'))
    {i j:ℕ} (hi:1≤ i) (hik:i≤k) (hj:1≤j) (hjl:j≤l)
    {I:ℕ→Isl} {Φ:ℕ→unitInterval×unitInterval→ℂ}
    {R':Isl} {bas':Set ℂ} {a' b':unitInterval→ℂ} {Ψ:unitInterval×unitInterval→ℂ}
    (G:Bdl A i R I (Z.bas B g₁ g₂) (fun v=>Z.rof B v g₁ g₂) (Z.pre g₁) (Z.pre g₂) Φ R' bas' a' b' Ψ)
    (hI:Z.v g₁ (Z.M g₁ i)=some (I i))
    (ha:a'=Z.term g₁ i∨a'=Z.term g₂ i)
    (hEither:Z.v g₁ (Z.M g₁ i)=W.v h₁ (W.M h₁ j)∨(i=1∧j=1))
    (hRange:range (W.term x j)⊆Hf Ψ):
    i=j∧Z.v g₁ (Z.M g₁ i)=W.v h₁ (W.M h₁ j)∧(k=l→J=J'):=by
  have hRoof:W.v x (W.M x j)=Z.v g₁ (Z.M g₁ i):=by
    rcases hEither with he|⟨rfl,rfl⟩
    · exact (actual_flank_label_eq D' hx hj hjl).trans he.symm
    · have F:=D.flank 1 hi hik
      have hBase:=actual_first_bdl_base Z G (F.1 1 hi le_rfl).1 (F.1 1 hi le_rfl).2.1 D.start₁ D.start₂ ha
      have hX:=actual_flank_start_target D' hx
      exact (actual_first_bdl_matched_roof W x G hBase (hX.2.1.mono hjl) hX.1 hRange).trans hI.symm
  obtain ⟨he,hFinal⟩:=actual_matched_side_full_targets D D' hs hx hi hik hj hjl G hI hRoof hRange
  exact ⟨he,hRoof.symm.trans (actual_flank_label_eq D' hx hj hjl),hFinal⟩

/-- Physical sides of prefix big rectangles in two different systems are
disjoint because the whole four actual harmonic leaves are disjoint. -/
theorem actual_prefix_sides_disjoint {Z:Sys A Λ} {W:Sys A Λ'} {B C:Rim A}
    {R J J':Isl} {k l:ℕ} {f g₁ g₂:Λ} {f' h₁ h₂:Λ'}
    (D:ActualFlankedRoute Z B R J k f g₁ g₂)
    (D':ActualFlankedRoute W C R J' l f' h₁ h₂)
    (hs:SeparatedFlanks Z W g₁ g₂ h₁ h₂)
    {i j:ℕ}(hi:1≤ i)(hik:i≤k)(hj:1≤j)(hjl:j≤l):
    Disjoint (sid (Z.pre g₁ i) (Z.pre g₂ i)) (sid (W.pre h₁ j) (W.pre h₂ j)):=by
  have F:=D.flank i hi hik
  have F':=D'.flank j hj hjl
  have hRange(x:Λ)(hx:x∈({g₁,g₂}:Set Λ)):
      range (Z.pre x i)⊆Z.γ x '' Z.dom x:=by
    have hH:Z.Hits x i:=(actual_flank_start_target D hx).2.1.mono hik
    exact (cut_range (hH.wk hi).c0_lt.le).trans (image_mono (Z.sub x i hi hH))
  have hRange'(x:Λ')(hx:x∈({h₁,h₂}:Set Λ')):
      range (W.pre x j)⊆W.γ x '' W.dom x:=by
    have hH:W.Hits x j:=(actual_flank_start_target D' hx).2.1.mono hjl
    exact (cut_range (hH.wk hj).c0_lt.le).trans (image_mono (W.sub x j hj hH))
  apply disjoint_left.2
  intro z hz hz'
  have H:∃x∈({g₁,g₂}:Set Λ),z∈Z.γ x '' Z.dom x:=by
    rcases hz with h|h
    · exact ⟨g₁,by simp,hRange _ (by simp) h⟩
    · exact ⟨g₂,by simp,hRange _ (by simp) h⟩
  have H':∃x∈({h₁,h₂}:Set Λ'),z∈W.γ x '' W.dom x:=by
    rcases hz' with h|h
    · exact ⟨h₁,by simp,hRange' _ (by simp) h⟩
    · exact ⟨h₂,by simp,hRange' _ (by simp) h⟩
  obtain ⟨g,hg,t,ht,he⟩:=H
  obtain ⟨h,hh,u,hu,he'⟩:=H'
  exact hs g hg h hh t ht u hu (he.trans he'.symm)

/-- Main physical two-system overlap. The two terminal subpaths may
come from completely different target annuli. A true interior crossing
of retained leaves with four disjoint genuine flanks forces exact
column match, and for the same full height identical target labels,
provided the roofs match or both are first columns. -/
theorem actual_two_system_terminal_overlap {Z:Sys A Λ} {W:Sys A Λ'} {B C:Rim A}
    {R J J':Isl} {k l:ℕ} {f g₁ g₂:Λ} {f' h₁ h₂:Λ'}
    (D:ActualFlankedRoute Z B R J k f g₁ g₂)
    (D':ActualFlankedRoute W C R J' l f' h₁ h₂)
    (hs:SeparatedFlanks Z W g₁ g₂ h₁ h₂)
    {i j:ℕ} (hi:1≤ i) (hik:i≤k) (hj:1≤j) (hjl:j≤l)
    (hEither:Z.v g₁ (Z.M g₁ i)=W.v h₁ (W.M h₁ j)∨(i=1∧j=1))
    {t u:ℝ} (ht:t∈Ioo (Z.c f (Z.M f i-1)) (Z.d f (Z.M f i-1)))
    (hu:u∈Ioo (W.c f' (W.M f' j-1)) (W.d f' (W.M f' j-1)))
    (hEq:Z.γ f t=W.γ f' u):
    i=j∧Z.v g₁ (Z.M g₁ i)=W.v h₁ (W.M h₁ j)∧(k=l→J=J'):=by
  have F:=D.flank i hi hik
  have F':=D'.flank j hj hjl
  have hH:Z.Hits f i:=F.2.1.2.1
  have hH':W.Hits f' j:=F'.2.1.2.1
  obtain ⟨R0,I,Φ,R',bas',a',b',Ψ,G,hR0,hI,ha,hb,hTerm⟩:=
    Sys.exists_bdl (Z:=Z) (B:=B) rectFact_checked actual_plane_cov hi F.1 (F.2.1.trans F.2.2.1.symm)
      hH (F.2.1.v_eq hi).symm F.2.2.2.1 F.2.2.2.2.1 F.2.2.2.2.2
  obtain ⟨R1,I',Φ',R'',bas'',a'',b'',Ψ',G',hR1,hI',ha',hb',hTerm'⟩:=
    Sys.exists_bdl (Z:=W) (B:=C) rectFact_checked actual_plane_cov hj F'.1 (F'.2.1.trans F'.2.2.1.symm)
      hH' (F'.2.1.v_eq hj).symm F'.2.2.2.1 F'.2.2.2.2.1 F'.2.2.2.2.2
  have eR:R0=R:=Option.some.inj (hR0.symm.trans D.start₁)
  have eR':R1=R:=Option.some.inj (hR1.symm.trans D'.start₁)
  subst R0;subst R1
  have hSd:=actual_prefix_sides_disjoint D D' hs hi hik hj hjl
  have hSmall:∀z∈sid a' b',z∉sid a'' b'':=
    fun z hz hz'=>disjoint_left.1 hSd (G.sids hz) (G'.sids hz')
  have hOp:Z.γ f t∈Op Ψ:=by
    have hIn:Z.γ f t∈Hf Ψ:=hTerm (by rw [Sys.term,range_cut (hH.last hi).1];exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
    rcases G.lit.hf_cases hIn with h|h|h
    · exact False.elim ((hH.wk hi).free_last ht R' (G.bas'_sub h))
    · exact False.elim ((hH.wk hi).free_last ht (I i) (G.big.rof_sub i hi le_rfl h))
    · exact h
  have hOp':W.γ f' u∈Op Ψ':=by
    have hIn:W.γ f' u∈Hf Ψ':=hTerm' (by rw [Sys.term,range_cut (hH'.last hj).1];exact ⟨u,Ioo_subset_Icc_self hu,rfl⟩)
    rcases G'.lit.hf_cases hIn with h|h|h
    · exact False.elim ((hH'.wk hj).free_last hu R'' (G'.bas'_sub h))
    · exact False.elim ((hH'.wk hj).free_last hu (I' j) (G'.big.rof_sub j hj le_rfl h))
    · exact h
  have H:=cross G.lit G'.lit hSmall ⟨Z.γ f t,hOp,hEq.symm ▸ hOp'⟩
  rcases H with h|h
  · rcases h with h|h
    · rcases ha' with e|e
      · exact actual_contained_side_match D D' hs (show h₁∈({h₁,h₂}:Set Λ') from by simp) hi hik hj hjl G (hI i hi le_rfl) ha hEither (e ▸ h)
      · exact actual_contained_side_match D D' hs (show h₂∈({h₁,h₂}:Set Λ') from by simp) hi hik hj hjl G (hI i hi le_rfl) ha hEither (e ▸ h)
    · rcases hb' with e|e
      · exact actual_contained_side_match D D' hs (show h₁∈({h₁,h₂}:Set Λ') from by simp) hi hik hj hjl G (hI i hi le_rfl) ha hEither (e ▸ h)
      · exact actual_contained_side_match D D' hs (show h₂∈({h₁,h₂}:Set Λ') from by simp) hi hik hj hjl G (hI i hi le_rfl) ha hEither (e ▸ h)
  · have hEither':W.v h₁ (W.M h₁ j)=Z.v g₁ (Z.M g₁ i)∨(j=1∧i=1):=hEither.imp Eq.symm And.symm
    have hs':SeparatedFlanks W Z h₁ h₂ g₁ g₂:=separated_flanks_symm hs
    rcases ha with e|e
    · obtain ⟨hIJ,hRoof,hJJ⟩:=actual_contained_side_match D' D hs' (show g₁∈({g₁,g₂}:Set Λ) from by simp) hj hjl hi hik G' (hI' j hj le_rfl) ha' hEither' (e ▸ h)
      exact ⟨hIJ.symm,hRoof.symm,fun e=>(hJJ e.symm).symm⟩
    · obtain ⟨hIJ,hRoof,hJJ⟩:=actual_contained_side_match D' D hs' (show g₂∈({g₁,g₂}:Set Λ) from by simp) hj hjl hi hik G' (hI' j hj le_rfl) ha' hEither' (e ▸ h)
      exact ⟨hIJ.symm,hRoof.symm,fun e=>(hJJ e.symm).symm⟩

end GeneralMultibrot.ActualMatchedRouteOverlap
