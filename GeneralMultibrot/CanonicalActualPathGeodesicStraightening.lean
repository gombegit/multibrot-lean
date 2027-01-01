/-
Private general-degree Multibrot AL3.0/6.2. Straightening genuine
simple disjoint physical marked paths to simultaneous hyperbolic
geodesics depends on their actual proper noncrossing, not a new
width bound after topological compression into the physical model.
This allows selecting an avoiding vertical access in the embedded
small disk without erroneously asserting that compression preserves
conformal widths.
-/
module
public import GeneralMultibrot.CanonicalActualFirstVertical
public import GeneralMultibrot.CanonicalAlternatingCrosscuts

@[expose] public section
open Set Filter Topology Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
set_option maxHeartbeats 2100000

/-- Actual proper half-plane path sorted into increasing real-end
order, retaining every interior point (orientation may reverse). -/
theorem actual_sort_HP_crosscut {a b:ℝ}(γ:Path (a:ℂ) (b:ℂ))
    (hInj:Injective γ)(hP:∀t∈Ioo (0:I) 1,γ t∈upperHP):
    ∃δ:Path ((min a b:ℝ):ℂ) ((max a b:ℝ):ℂ),Injective δ∧
      (∀t∈Ioo (0:I) 1,δ t∈upperHP)∧
      ∀v∈Ioo (0:I) 1,∃t∈Ioo (0:I) 1,δ v=γ t:=by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨γ,hInj,hP,fun v hv=>⟨v,hv,rfl⟩⟩
  · rw [min_eq_right h,max_eq_left h]
    have hSym(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    refine ⟨γ.symm,hInj.comp unitInterval.symm_bijective.injective,fun t ht=>hP _ (hSym t ht),?_⟩
    exact fun v hv=>⟨unitInterval.symm v,hSym v hv,rfl⟩

/-- Disjoint actual proper HP paths cannot have alternating ideal
endpoints, regardless of their chosen two orientations. -/
theorem actual_HP_nonlink_of_disjoint_paths {a b c d:ℝ}(γ:Path (a:ℂ) (b:ℂ))(η:Path (c:ℂ) (d:ℂ))
    (hγI:Injective γ)(hηI:Injective η)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP)(hη:∀t∈Ioo (0:I) 1,η t∈upperHP)
    (hDis:Disjoint (γ '' Ioo (0:I) 1) (η '' Ioo (0:I) 1)):
    HPNonlinked a b c d:=by
  obtain ⟨γ',hγ'I,hγ',hγsrc⟩:=actual_sort_HP_crosscut γ hγI hγ
  obtain ⟨η',hη'I,hη',hηsrc⟩:=actual_sort_HP_crosscut η hηI hη
  change ¬(min a b<min c d∧min c d<max a b∧max a b<max c d)∧
    ¬(min c d<min a b∧min a b<max c d∧max c d<max a b)
  constructor
  · intro h
    obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts (h.1.trans h.2.1) h.1 h.2.1
      (fun he=>h.2.2.not_ge he.2) γ' η' hγ'I hγ' hη'
    obtain ⟨u,hu,huEq⟩:=hγsrc s hs
    obtain ⟨v,hv,hvEq⟩:=hηsrc t ht
    exact disjoint_left.1 hDis ⟨u,hu,rfl⟩ ⟨v,hv,hvEq.symm.trans (he.symm.trans huEq)⟩
  · intro h
    obtain ⟨s,hs,t,ht,he⟩:=alternating_halfplane_crosscuts (h.1.trans h.2.1) h.1 h.2.1
      (fun he=>h.2.2.not_ge he.2) η' γ' hη'I hη' hγ'
    obtain ⟨v,hv,hvEq⟩:=hηsrc s hs
    obtain ⟨u,hu,huEq⟩:=hγsrc t ht
    exact disjoint_left.1 hDis ⟨u,hu,rfl⟩ ⟨v,hv,hvEq.symm.trans (he.trans huEq)⟩

/-- Mobius image of a true proper marked HP path, including exact
finite ordinary endpoint values. -/
theorem HPDeck.actual_map_proper_HP_path {P:ℂ→ℂ}{h:ℝ}(D:HPDeck P h)
    {x y:ℝ}(hx:D.c*x+D.d≠0)(hy:D.c*y+D.d≠0)
    (γ:Path (x:ℂ) (y:ℂ))(hInj:Injective γ)(hγ:∀t∈Ioo (0:I) 1,γ t∈upperHP):
    ∃δ:Path (D.phase x:ℂ) (D.phase y:ℂ),Injective δ∧
      (∀t∈Ioo (0:I) 1,δ t∈upperHP)∧∀t,δ t=D.map (γ t):=by
  have hden(t:I):(D.c:ℂ)*γ t+D.d≠0:=by
    by_cases h0:t=0
    · rw [h0,γ.source];exact_mod_cast hx
    by_cases h1:t=1
    · rw [h1,γ.target];exact_mod_cast hy
    exact realMobius_den D.cd_ne (hγ _ ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
      lt_of_le_of_ne (unitInterval.le_one t) h1⟩)
  have hc:Continuous (D.map∘γ):=by
    change Continuous (fun t:I=>((D.a:ℂ)*γ t+D.b)/((D.c:ℂ)*γ t+D.d))
    exact ((continuous_const.mul γ.continuous).add continuous_const).div
      ((continuous_const.mul γ.continuous).add continuous_const) hden
  have h0:D.map (x:ℂ)=(D.phase x:ℂ):=by unfold HPDeck.map realMobius HPDeck.phase;push_cast;rfl
  have h1:D.map (y:ℂ)=(D.phase y:ℂ):=by unfold HPDeck.map realMobius HPDeck.phase;push_cast;rfl
  let δ:Path (D.phase x:ℂ) (D.phase y:ℂ):=⟨⟨D.map∘γ,hc⟩,
    by change D.map (γ 0)=_;rw [γ.source,h0],by change D.map (γ 1)=_;rw [γ.target,h1]⟩
  refine ⟨δ,?_,fun t ht=>D.maps (hγ t ht),fun _=>rfl⟩
  intro s t he
  apply hInj
  change ((D.a:ℂ)*γ s+D.b)/((D.c:ℂ)*γ s+D.d)=
    ((D.a:ℂ)*γ t+D.b)/((D.c:ℂ)*γ t+D.d) at he
  have hE:((D.a:ℂ)*γ s+D.b)*((D.c:ℂ)*γ t+D.d)=
    ((D.a:ℂ)*γ t+D.b)*((D.c:ℂ)*γ s+D.d):=(div_eq_div_iff (hden s) (hden t)).mp he
  have hDet:(D.a:ℂ)*D.d-D.b*D.c=1:=by exact_mod_cast D.M.det
  linear_combination hE-(γ s-γ t)*hDet

/-- Actual geometric substitute for a new width lower bound after
compressing the original wide classes into an embedded smaller disk.
Any disjoint, physically simple proper representatives whose exact
ordinary marks are nonduplicated modulo deck transformations yield
simultaneously physically embedded disjoint geodesics. -/
theorem actual_simultaneous_geodesic_from_physical_paths {ι κ:Type*}{Y:Set ℂ}
    {N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(base:ι)
    (R:κ→PickedHPArc H base)
    (γ:∀i:κ,Path ((R i).a:ℂ) ((R i).b:ℂ))
    (hγI:∀i,Injective (γ i))
    (hγ:∀i t,t∈Ioo (0:I) 1→γ i t∈upperHP)
    (hPhysI:∀i,InjOn (physicalHP (P base) (h base)∘γ i) (Ioo (0:I) 1))
    (hDis:Pairwise fun i j=>Disjoint
      ((physicalHP (P base) (h base)∘γ i) '' Ioo (0:I) 1)
      ((physicalHP (P base) (h base)∘γ j) '' Ioo (0:I) 1))
    (hDistinct:∀i j,i≠j→∀(T T':ℂ→ℂ)(L:Lift (P base) (P base) (h base) (h base) T T')
      (a b c d:ℝ),Mob (h base) (h base) T a b c d→
      ¬HPEndsSame ((a*(R i).a+b)/(c*(R i).a+d)) ((a*(R i).b+b)/(c*(R i).b+d)) (R j).a (R j).b):
    (∀i,InjOn (physicalHP (P base) (h base)) (hpGeodesic (R i).a (R i).b))∧
      Pairwise (fun i j=>Disjoint
        (physicalHP (P base) (h base) '' hpGeodesic (R i).a (R i).b)
        (physicalHP (P base) (h base) '' hpGeodesic (R j).a (R j).b)):=by
  apply actual_simultaneous_geodesic_representatives H base R _ hDistinct
  intro i j T T' L a b c d M
  let D:HPDeck (P base) (h base):=⟨T,T',L,a,b,c,d,M⟩
  obtain ⟨δ,hδI,hδ,hδEq⟩:=D.actual_map_proper_HP_path
    (HPDeck.phase_den (R i).left D) (HPDeck.phase_den (R i).right D) (γ i) (hγI i) (hγ i)
  change HPNonlinked (D.phase (R i).a) (D.phase (R i).b) (R j).a (R j).b
  by_cases hdis:Disjoint (δ '' Ioo (0:I) 1) (γ j '' Ioo (0:I) 1)
  · exact actual_HP_nonlink_of_disjoint_paths δ (γ j) hδI (hγI j) hδ (hγ j) hdis
  obtain ⟨w,⟨s,hs,hsw⟩,⟨t,ht,htw⟩⟩:=not_disjoint_iff.mp hdis
  have hst:δ s=γ j t:=hsw.trans htw.symm
  have hPhys:∀v∈Ioo (0:I) 1,physicalHP (P base) (h base) (δ v)=
      physicalHP (P base) (h base) (γ i v):=by
    intro v hv
    change P base (sl (h base) (δ v))=P base (sl (h base) (γ i v))
    rw [hδEq]
    exact D.preserves (H.pos _) (hγ i v hv)
  have hEq:physicalHP (P base) (h base) (γ i s)=physicalHP (P base) (h base) (γ j t):=
    (hPhys s hs).symm.trans (congrArg _ hst)
  have hij:i=j:=by
    by_contra he
    exact disjoint_left.1 (hDis he) ⟨s,hs,rfl⟩ ⟨t,ht,hEq.symm⟩
  subst j
  have heq:s=t:=hPhysI i hs ht hEq
  have hPin:sl (h base) (δ t)=sl (h base) (γ i t):=congrArg _ (heq ▸ hst)
  have hSlδ:MapsTo (sl (h base)∘δ) (Ioo (0:I) 1) (S (h base)):=
    fun v hv=>sl_maps (H.pos _) (hδ v hv)
  have hSlγ:MapsTo (sl (h base)∘γ i) (Ioo (0:I) 1) (S (h base)):=
    fun v hv=>sl_maps (H.pos _) (hγ i v hv)
  have hUniq:∀v∈Ioo (0:I) 1,sl (h base) (δ v)=sl (h base) (γ i v):=
    (H.af base).uniq isPreconnected_Ioo
      ((sl_diff _).continuousOn.comp δ.continuous.continuousOn hδ)
      ((sl_diff _).continuousOn.comp (γ i).continuous.continuousOn (hγ i))
      hSlδ hPhys ht hPin
  have hSame(v:I)(hv:v∈Ioo (0:I) 1):δ v=γ i v:=by
    have he:=congrArg (se (h base)) (hUniq v hv)
    rwa [se_sl (H.pos _) (hδ v hv),se_sl (H.pos _) (hγ i v hv)] at he
  have hClosed:closure (Ioo (0:I) 1)⊆{v|δ v=γ i v}:=closure_minimal hSame
    (isClosed_eq δ.continuous (γ i).continuous)
  have h0:δ 0=γ i 0:=hClosed (by rw [closure_Ioo (by norm_num:(0:I)≠1)];exact ⟨le_rfl,by norm_num⟩)
  have h1:δ 1=γ i 1:=hClosed (by rw [closure_Ioo (by norm_num:(0:I)≠1)];exact ⟨by norm_num,le_rfl⟩)
  rw [δ.source,(γ i).source] at h0
  rw [δ.target,(γ i).target] at h1
  have he₀:D.phase (R i).a=(R i).a:=ofReal_injective h0
  have he₁:D.phase (R i).b=(R i).b:=ofReal_injective h1
  rw [he₀,he₁]
  simp [HPNonlinked]

end GeneralMultibrot.CanonicalIdeal
