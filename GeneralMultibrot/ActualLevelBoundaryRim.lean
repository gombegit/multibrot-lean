/- Genuine two-sided physical collars around every actual analytic
level disk. The full planar rim of disjoint islands, including the
outer complement, has exactly the inherited side orientation. -/
module
public import GeneralMultibrot.ActualPlanarLevelArch
public import GeneralMultibrot.RouteOrderG

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open GeneralMultibrot GeneralMultibrot.RouteOrder
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualAnalyticRingLevel
namespace GeneralMultibrot.ActualLevelBoundaryRim
set_option maxHeartbeats 6000000

/-- A sufficiently narrow true normalized level band lies in any
prescribed open neighborhood of the entire physical level contour. -/
theorem level_collar_in_neighborhood {V O:Set ℂ} (D:LevelDisk V)
    (hO:IsOpen O) (hFront:frontier V⊆O):
    ∃δ>0,∀z∈D.ambient,|D.M.u z-D.s|<δ→z∈O:=by
  let C:=closure D.ambient\O
  have hc:IsCompact C:=D.ambientBounded.isCompact_closure.diff hO
  by_cases h:C.Nonempty
  · obtain ⟨z,hz,hmin⟩:=hc.exists_isMinOn h (show ContinuousOn (fun z=>|D.M.u z-D.s|) C from (D.M.cont.sub continuous_const).abs.continuousOn)
    have hδ:0 < |D.M.u z-D.s| := by
      apply abs_pos.mpr
      intro he
      exact hz.2 (hFront (D.frontier_eq.symm ▸ (show D.M.u z=D.s from sub_eq_zero.mp he)))
    refine ⟨_,hδ,fun w hw hlt=>?_⟩
    by_contra hn
    exact not_lt_of_ge (hmin (show w∈C from ⟨subset_closure hw,hn⟩)) hlt
  · refine ⟨1,one_pos,fun z hz _=>?_⟩
    by_contra hn
    exact h ⟨z,subset_closure hz,hn⟩

/-- Actual period-one embedded analytic collar, with full physical
inner and outer sides exactly the level disk and its complement. -/
theorem actual_level_boundary_ring {V O:Set ℂ} (D:LevelDisk V)
    (hO:IsOpen O) (hFront:frontier V⊆O):
    ∃R:RouteOrder.Ring ℂ,range R.c=frontier V∧
      ∀x r:ℝ,r∈Ioo (-1) 1→R.E (x,r)∈O∧
        (R.E (x,r)∈V↔r<0)∧(R.E (x,r)∈closure V↔r≤0):=by
  obtain ⟨ε,hε,hNear⟩:=level_collar_in_neighborhood D hO hFront
  let δ:ℝ:=min (D.s/2) (min ((1-D.s)/2) (ε/2))
  have hδ:0<δ:=lt_min (half_pos D.spos) (lt_min (by linarith [D.slt]) (half_pos hε))
  have hd1:δ≤D.s/2:=min_le_left _ _
  have hd2:δ≤(1-D.s)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hd3:δ≤ε/2:=(min_le_right _ _).trans (min_le_right _ _)
  let h:=D.C.h
  have hh:0<h:=D.C.chart.af.h_pos
  let L:ℝ×ℝ→ℂ:=fun p=>(p.1:ℂ)+(((D.s+δ*p.2)*h:ℝ):ℂ)*I
  let L':ℂ→ℝ×ℝ:=fun z=>(z.re,(z.im/h-D.s)/δ)
  have hLc:Continuous L:=by unfold L;fun_prop
  have hL'c:Continuous L':=by unfold L';fun_prop
  have hLre(p:ℝ×ℝ):(L p).re=p.1:=by simp [L]
  have hLim(p:ℝ×ℝ):(L p).im=(D.s+δ*p.2)*h:=by simp [L]
  have hL'L(p:ℝ×ℝ):L' (L p)=p:=by
    ext <;> simp [L',hLre,hLim,hh.ne',hδ.ne']
  have hLL'(z:ℂ):L (L' z)=z:=by
    apply Complex.ext
    · simp [L,hLre,L']
    · rw [hLim];dsimp [L'];field_simp [hδ.ne',hh.ne'];ring
  let B:Set (ℝ×ℝ):=univ×ˢIoo (-1:ℝ) 1
  have hLm:MapsTo L B (S h):=by
    intro p hp
    have h1: -δ<δ*p.2:=by nlinarith [mul_lt_mul_of_pos_left hp.2.1 hδ]
    have h2:δ*p.2<δ:=by nlinarith [mul_lt_mul_of_pos_left hp.2.2 hδ]
    have h3:0<D.s+δ*p.2:=by linarith
    have h4:D.s+δ*p.2<1:=by linarith
    change 0<(L p).im∧(L p).im<h
    rw [hLim]
    exact ⟨mul_pos h3 hh,by simpa using mul_lt_mul_of_pos_right h4 hh⟩
  let E:ℝ×ℝ→ℂ:=fun p=>D.C.P (L p)
  have hEd:ContinuousOn E B:=D.C.chart.af.diff.continuousOn.comp hLc.continuousOn hLm
  have hOp(S₀:Set (ℝ×ℝ))(hSub:S₀⊆B)(hS:IsOpen S₀):IsOpen (E '' S₀):=by
    have he:L '' S₀=L' ⁻¹' S₀:=by
      ext z;constructor
      · rintro ⟨p,hp,rfl⟩;exact show L' (L p)∈S₀ by rwa [hL'L]
      · intro hz;exact ⟨L' z,hz,hLL' z⟩
    rw [show E '' S₀=D.C.P '' (L '' S₀) by simp [E,image_image]]
    apply GeneralMultibrot.CanonicalCoreArea.image_open D.C.chart.af
    · rw [he];exact hS.preimage hL'c
    · rintro _ ⟨p,hp,rfl⟩;exact hLm (hSub hp)
  have hPer(x r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):E (x+1,r)=E (x,r):=by
    change D.C.P (L (x+1,r))=D.C.P (L (x,r))
    rw [show L (x+1,r)=L (x,r)+1 by simp [L];ring]
    exact D.C.chart.af.period _ (hLm ⟨mem_univ _,hr⟩)
  have hInj(x y:ℝ)(r:ℝ)(hr:r∈Ioo (-1:ℝ) 1)(r':ℝ)(hr':r'∈Ioo (-1:ℝ) 1)
      (he:E (x,r)=E (y,r')):r=r'∧∃n:ℤ,y=x+n:=by
    obtain ⟨n,hn⟩:=D.C.fibers _ (hLm (show (x,r)∈B from ⟨mem_univ _,hr⟩)) _ (hLm (show (y,r')∈B from ⟨mem_univ _,hr'⟩)) he
    have hi:(D.s+δ*r')*h=(D.s+δ*r)*h:=by simpa [hLim,add_im] using congrArg Complex.im hn
    have he':D.s+δ*r'=D.s+δ*r:=mul_right_cancel₀ hh.ne' hi
    have he'':δ*r'=δ*r:=by linarith
    refine ⟨(mul_left_cancel₀ hδ.ne' he'').symm,n,?_⟩
    simpa [hLre,add_re] using congrArg Complex.re hn
  let R:RouteOrder.Ring ℂ:=⟨E,hEd,hOp,hPer,hInj⟩
  have hRc:range R.c=frontier V:=by
    have he: R.c=levelCurve D.C D.s:=by
      funext x;change D.C.P (L (x,0))=levelCurve D.C D.s x;simp [L,levelCurve,h]
    rw [he]
    exact subset_antisymm (fun z ⟨x,e⟩=>e ▸ D.contour.2.2 (mem_univ x)) (D.contour.2.1 ▸ image_subset_range _ _)
  refine ⟨R,hRc,?_⟩
  intro x r hr
  have hS:(x,r)∈B:=⟨mem_univ _,hr⟩
  have hMap:E (x,r)∈D.ambient\D.core:=D.C.chart.af.maps (hLm hS)
  have hU:D.M.u (E (x,r))=D.s+δ*r:=by
    change D.M.u (D.C.P (L (x,r)))=_
    rw [D.M.strip _ (hLm hS),hLim,mul_div_cancel_right₀ _ hh.ne']
  have hClose: |D.M.u (E (x,r))-D.s| < ε :=by
    rw [hU,add_sub_cancel_left,abs_mul,abs_of_pos hδ]
    have hR:|r|<1:=abs_lt.2 hr
    nlinarith [mul_lt_mul_of_pos_left hR hδ]
  refine ⟨hNear _ hMap.1 hClose,?_,?_⟩
  · change E (x,r)∈V↔r<0
    rw [D.exactDisk]
    change D.M.u (E (x,r))<D.s↔r<0
    rw [hU]
    constructor
    · intro hlt;by_contra! hr
      nlinarith [mul_nonneg hδ.le hr]
    · intro hlt;linarith [mul_neg_of_pos_of_neg hδ hlt]
  · change E (x,r)∈closure V↔r≤0
    rw [D.closure_eq]
    change D.M.u (E (x,r))≤D.s↔r≤0
    rw [hU]
    constructor
    · intro he;by_contra! hr
      nlinarith [mul_pos hδ hr]
    · intro he;linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le he]

/-- Radial sign reversal without changing the physical circle. -/
def reverseRing (R:RouteOrder.Ring ℂ):RouteOrder.Ring ℂ where
  E:=fun p=>R.E (p.1,-p.2)
  cont:=R.cont.comp (by fun_prop) (fun p hp=>⟨mem_univ _,by constructor <;> linarith [hp.2.1,hp.2.2]⟩)
  opn:=by
    intro O hSub hO
    let g:ℝ×ℝ→ℝ×ℝ:=fun p=>(p.1,-p.2)
    have hg:Continuous g:=by unfold g;fun_prop
    have he:g '' O=g ⁻¹' O:=by
      ext p;constructor
      · rintro ⟨x,hx,rfl⟩;simpa [g] using hx
      · intro hp;exact ⟨g p,hp,by simp [g]⟩
    change IsOpen ((R.E ∘ g) '' O)
    rw [show (R.E ∘ g) '' O=R.E '' (g '' O) by rw [image_image];rfl]
    apply R.opn _ ?_ (by rw [he];exact hO.preimage hg)
    rintro _ ⟨p,hp,rfl⟩
    have hp':=hSub hp
    exact ⟨mem_univ _,by dsimp [g];constructor <;> linarith [hp'.2.1,hp'.2.2]⟩
  per:=fun x r hr=>R.per x (-r) (by constructor <;> linarith [hr.1,hr.2])
  inj:=by
    intro x y r hr r' hr' e
    obtain ⟨he,hn⟩:=R.inj x y (-r) (by constructor <;> linarith [hr.1,hr.2]) (-r') (by constructor <;> linarith [hr'.1,hr'.2]) e
    exact ⟨by linarith,hn⟩

/-- Genuine finite physical planar side circles; one boundary per
island, each collar avoids every other island, not just its interior. -/
theorem actual_planar_level_rim {ι:Type} [Finite ι] {V:Set ℂ} {K:ι→Set ℂ}
    (D0:LevelDisk V) (D:∀i,LevelDisk (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j)))):
    let A:=planarArch D0.jordan (fun i=>(D i).jordan) hNest hDis
    ∃B:Rim A,(∀I,B.Cir I=PUnit):=by
  classical
  let A:=planarArch D0.jordan (fun i=>(D i).jordan) hNest hDis
  let O(I:Option ι):Set ℂ:=(⋃J:{J:Option ι//J≠I},A.isle J)ᶜ
  have hO(I:Option ι):IsOpen (O I):=(isClosed_iUnion_of_finite fun J:{J:Option ι//J≠I}=>A.closed J).isOpen_compl
  have hOsub(I:Option ι):A.isle I⊆O I:=by
    intro z hz hn
    obtain ⟨J,hJ⟩:=mem_iUnion.1 hn
    exact J.2 (A.disj _ _ _ hJ hz)
  have hAvoid(I:Option ι)(z:ℂ)(hz:z∈O I)(J:Option ι)(hne:J≠I):z∉A.isle J:=fun h=>hz (mem_iUnion.2 ⟨⟨J,hne⟩,h⟩)
  have hRing(I:Option ι):∃R:RouteOrder.Ring ℂ,range R.c=A.isle I\A.intr I∧
      ∀x r:ℝ,r∈Ioo (-1) 1→R.E (x,r)∈O I∧(R.E (x,r)∈A.intr I↔r<0):=by
    cases I with
    | none=>
      have hFront:frontier V⊆A.isle none:=by intro z hz;rw [D0.jordan.isOpen.frontier_eq] at hz;exact hz.2
      obtain ⟨R,hR,hSide⟩:=actual_level_boundary_ring D0 (hO none) (hFront.trans (hOsub none))
      refine ⟨reverseRing R,?_,?_⟩
      · have he:(reverseRing R).c=R.c:=by funext x;simp only [reverseRing,RouteOrder.Ring.c,neg_zero]
        rw [he,hR,D0.jordan.isOpen.frontier_eq]
        ext z;change (z∈closure V∧z∉V)↔(z∉V∧¬z∉closure V)
        tauto
      · intro x r hr
        have he:=hSide x (-r) (by constructor <;> linarith [hr.1,hr.2])
        refine ⟨he.1,?_⟩
        change ¬R.E (x,-r)∈closure V↔r<0
        rw [he.2.2]
        constructor <;> intro h <;> linarith
    | some i=>
      have hFront:frontier (K i)⊆A.isle (some i):=frontier_subset_closure
      obtain ⟨R,hR,hSide⟩:=actual_level_boundary_ring (D i) (hO (some i)) (hFront.trans (hOsub (some i)))
      refine ⟨R,?_,fun x r hr=>⟨(hSide x r hr).1,(hSide x r hr).2.1⟩⟩
      rw [hR,(D i).jordan.isOpen.frontier_eq];rfl
  choose rings hR hSide using hRing
  let B:Rim A:={
    opn:=isOpen_univ
    Cir:=fun _=>PUnit
    ring:=fun I _=>rings I
    side:=by
      intro I κ T hI x r hr
      obtain ⟨hO',hInt⟩:=hSide I x r hr
      rw [A.mem_S]
      constructor
      · intro he;have hn:=he.2 I hI;rw [hInt] at hn;exact le_of_not_gt hn
      · intro he
        refine ⟨mem_univ _,fun J hJ hn=>?_⟩
        by_cases hJI:J=I
        · subst J;rw [hInt] at hn;linarith
        · exact hAvoid I _ hO' J hJI (A.sub J hn)
    sub:=fun I κ x=>by
      have h: (rings I).c x∈range (rings I).c:=mem_range_self _
      rw [hR] at h;exact h.1
    cover:=by
      intro I x hI hS
      have h: x∈A.isle I\A.intr I:=⟨hI,(A.mem_S.1 hS).2 I (notMem_empty I)⟩
      rw [←hR] at h
      obtain ⟨r,hr,he⟩:=(rings I).fract h
      exact ⟨PUnit.unit,r,hr,he⟩
    uniq:=fun _ _ _ _ _ _=>Subsingleton.elim _ _}
  exact ⟨B,fun I=>rfl⟩

end GeneralMultibrot.ActualLevelBoundaryRim
