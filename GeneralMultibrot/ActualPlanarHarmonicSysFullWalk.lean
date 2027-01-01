/-
Actual harmonic foliation of an analytic-hole Jordan annulus,
through all other genuine analytic disjoint islands. This constructs
the full literal first-hit Sys of disjoint physical arcs, not a
supplied abstract itinerary or bounded visit count.
-/
module
public import GeneralMultibrot.ActualPlanarHarmonicSys
public import GeneralMultibrot.ActualFiniteContactWalkPassages

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open GeneralMultibrot GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.ActualHarmonicLeafSegments
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarHarmonicSys GeneralMultibrot.ActualFiniteContactWalkPassages
namespace GeneralMultibrot.ActualPlanarHarmonicSysFullWalk
set_option maxHeartbeats 7000000

/-- All physical exterior segments between true analytic islands of
one normalized harmonic annulus are realized by the checked `Sys`.
Every visit is recovered from actual finite physical contacts;
complete boundary-to-boundary fiber injectivity is also derived. -/
theorem actual_planar_harmonic_sys_full_walk {ι:Type} [Finite ι] {V:Set ℂ} {K:ι→Set ℂ}
    (hV:TauCeti.IsJordanDomain V) (D:∀i,LevelDisk (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    (j:ι) (C:RingCoordinates V (closure (K j))) :
    let A:=planarArch hV (fun i=>(D i).jordan) hNest hDis
    ∃F:ℂ→ℂ,ContinuousOn F (closedStrip C.h)∧
      EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)∧
      ∃Z:Sys A (Ico (0:ℝ) 1),
        (∀x t,Z.γ x t=closedLeaf F C.h x t)∧(∀x,Z.dom x=Icc 0 C.h)∧
        (∀x,Z.v x 0=some none)∧
        (∀x,Z.v x (Z.len x)=some (some j))∧
        (∀x,Z.c x 0=0∧Z.d x (Z.len x-1)=C.h)∧
        (∀x,Wk A (Z.v x) (Z.len x) (Z.γ x) (Z.c x) (Z.d x))∧
        (∀x n,n<Z.len x→Z.v x n≠some (some j))∧
        (∀x n,n+1<Z.len x→∃J,Z.v x (n+1)=some J∧
          MapsTo (Z.γ x) (Icc (Z.d x n) (Z.c x (n+1))) (A.isle J)):=by
  classical
  let A:=planarArch hV (fun i=>(D i).jordan) hNest hDis
  have hh:=C.chart.af.h_pos
  obtain ⟨M⟩:=marked_ring_height_exists hV.isOpen (D j).jordan.isCompact_closure (hNest j) C
  obtain ⟨F,hFc,hFE,hF0,hF1,hFib,hMap⟩:=actual_closed_harmonic_strip hV (D j).jordan.isCompact_closure (hNest j) C M
    (D j).ambientOpen (D j).coreCompact (D j).coreNonempty (D j).C (D j).M (D j).spos (D j).slt (D j).closure_eq
  rw [←(D j).frontier_eq] at hF0
  have hLeafDom(x t:ℝ)(ht:t∈Icc 0 C.h):((C.h-t:ℝ):ℂ)+(x:ℂ)*I∈closedStrip C.h:=by
    change 0≤(((C.h-t:ℝ):ℂ)+(x:ℂ)*I).re∧(((C.h-t:ℝ):ℂ)+(x:ℂ)*I).re≤C.h
    simp
    constructor <;> linarith [ht.1,ht.2]
  have hLeafMid(x t:ℝ)(ht:t∈Ioo 0 C.h):((C.h-t:ℝ):ℂ)+(x:ℂ)*I∈verticalStrip C.h:=by
    change 0<(((C.h-t:ℝ):ℂ)+(x:ℂ)*I).re∧(((C.h-t:ℝ):ℂ)+(x:ℂ)*I).re<C.h
    simp
    constructor <;> linarith [ht.1,ht.2]
  have hLeafForm(x t:ℝ)(ht:t∈Ioo 0 C.h):closedLeaf F C.h x t=harmonicLeaf C (-x) (C.h-t):=by
    unfold closedLeaf harmonicLeaf
    rw [hFE (hLeafMid x t ht)]
    change C.P (I*(((C.h-t:ℝ):ℂ)+(x:ℂ)*I))=C.P (((-x:ℝ):ℂ)+((C.h-t:ℝ):ℂ)*I)
    congr 1
    push_cast
    linear_combination (x:ℂ)*I_sq
  have hLeafC(x:ℝ):ContinuousOn (closedLeaf F C.h x) (Icc 0 C.h):=hFc.comp (by fun_prop) (fun t ht=>hLeafDom x t ht)
  have hLeafU(x t:ℝ)(ht:t∈Ioo 0 C.h):closedLeaf F C.h x t∈V\closure (K j):=by
    unfold closedLeaf
    rw [hFE (hLeafMid x t ht)]
    exact C.chart.af.maps (GeneralMultibrot.CanonicalFullContinuum.rotate_to_horizontal (hLeafMid x t ht))
  have hStart(x:ℝ):closedLeaf F C.h x 0∈frontier V:=by
    have e:F ((C.h:ℂ)+(x:ℂ)*I)∈frontier V:=hF1 ▸ mem_range_self x
    simpa [closedLeaf] using e
  have hEnd(x:ℝ):closedLeaf F C.h x C.h∈frontier (K j):=by
    have e:F ((x:ℂ)*I)∈frontier (K j):=hF0 ▸ mem_range_self x
    simpa [closedLeaf] using e
  have hFinite(x:ℝ):(boundaryContacts A (closedLeaf F C.h x) 0 C.h).Finite:=by
    let T (i:{i:ι//i≠j}):Set ℝ:={y∈Ioo 0 C.h|harmonicLeaf C (-x) y∈(levelCurve (D i).C (D i).s) '' Icc 0 1}
    have hT(i:{i:ι//i≠j}):(T i).Finite:=by
      obtain ⟨ha,hImg,hMaps⟩:=(D i).contour
      have hMap:MapsTo (levelCurve (D i).C (D i).s) univ (V\closure (K j)):=by
        intro u hu
        have hf:=hMaps hu
        have hcl:=frontier_subset_closure hf
        exact ⟨hNest i hcl,fun hn=>disjoint_left.1 (hDis i.2) hcl hn⟩
      obtain ⟨_,_,_,_,hF,_⟩:=actual_harmonic_leaf_finite_contour_contacts hV.isOpen (D j).jordan.isCompact_closure C ha hMap
      exact hF (-x)
    have hUnion:(⋃i:{i:ι//i≠j},(fun y:ℝ=>C.h-y) '' T i).Finite:=Set.finite_iUnion fun i=>(hT i).image _
    apply ((Set.finite_singleton (0:ℝ)).insert C.h |>.union hUnion).subset
    intro t ht
    by_cases h0:t=0
    · exact Or.inl (Or.inr h0)
    by_cases h1:t=C.h
    · exact Or.inl (Or.inl h1)
    have hti:t∈Ioo 0 C.h:=⟨lt_of_le_of_ne ht.1.1 (Ne.symm h0),lt_of_le_of_ne ht.1.2 h1⟩
    obtain ⟨i,hi,hi'⟩:=ht.2
    have hz:=hLeafU x t hti
    cases i with
    | none=>exact False.elim (hi hz.1)
    | some i=>
      have hiN:i≠j:=fun he=>hz.2 (he ▸ hi)
      have hfront:closedLeaf F C.h x t∈frontier (K i):=by
        rw [(D i).jordan.isOpen.frontier_eq];exact ⟨hi,hi'⟩
      have hHeight:C.h-t∈Ioo 0 C.h:=⟨by linarith [hti.2],by linarith [hti.1]⟩
      have hMem:C.h-t∈T ⟨i,hiN⟩:=by
        refine ⟨hHeight,?_⟩
        rw [(D i).contour.2.1,←hLeafForm x t hti]
        exact hfront
      exact Or.inr (mem_iUnion.2 ⟨⟨i,hiN⟩,C.h-t,hMem,by ring⟩)
  have hWalk(x:Ico (0:ℝ) 1):∃m:ℕ,∃v:ℕ→Option (Option ι),∃c d:ℕ→ℝ,
      Wk A v m (closedLeaf F C.h x) c d∧c 0=0∧d (m-1)=C.h∧v 0=some none∧v m=some (some j)∧
      (∀n,n+1<m→∃J,v (n+1)=some J∧MapsTo (closedLeaf F C.h x) (Icc (d n) (c (n+1))) (A.isle J)):=by
    have h1:=hStart x
    have h2:=hEnd x
    rw [hV.isOpen.frontier_eq] at h1
    rw [(D j).jordan.isOpen.frontier_eq] at h2
    exact actual_finite_contact_walk_passages hh (hLeafC x) (mapsTo_univ _ _) (hFinite x)
      (I:=none) (J:=some j) h1.2 (not_not_intro h1.1) h2.1 h2.2
      (fun t ht hn=>(hn (hLeafU x t ht).1)) (fun t ht hn=>(hLeafU x t ht).2 hn)
  choose m v c d hWk hc hd hv0 hvM hPas using hWalk
  let γ:=fun x:Ico (0:ℝ) 1=>closedLeaf F C.h x
  have hInject:InjOn (fun z:(↥(Ico (0:ℝ) 1))×ℝ=>γ z.1 z.2) {z|z.2∈Icc 0 C.h}:=by
    intro z hz w hw e
    obtain ⟨n,hn⟩:=(hFib _ (hLeafDom z.1 z.2 hz) _ (hLeafDom w.1 w.2 hw)).1 e
    have ht:w.2=z.2:=by have h:=congrArg Complex.re hn;simp at h;linarith
    have hθ:(w.1:ℝ)=(z.1:ℝ)+n:=by simpa [add_im,mul_im] using congrArg Complex.im hn
    have hL:(-1:ℤ)<n:=by exact_mod_cast (show -(1:ℝ)<(n:ℝ) by linarith [z.1.2.1,z.1.2.2,w.1.2.1,w.1.2.2])
    have hR:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [z.1.2.1,z.1.2.2,w.1.2.1,w.1.2.2])
    have hn0:n=0:=by omega
    refine Prod.ext (Subtype.ext ?_) ht.symm
    simpa [hn0] using hθ.symm
  let Z:Sys A (Ico (0:ℝ) 1):={
    v:=v
    len:=m
    γ:=γ
    c:=c
    d:=d
    dom:=fun _=>Icc 0 C.h
    wk:=fun x k hk hHit=>by
      obtain ⟨n,hn,hmet⟩:=hHit
      have hp:0<hit (v x) k:=hit_pos hk ⟨n,hmet⟩
      exact walk_prefix (hWk x) hp ((hit_le hmet).trans hn)
    sub:=fun x k hk hHit=>by
      obtain ⟨n,hn,hmet⟩:=hHit
      have hp:0<hit (v x) k:=hit_pos hk ⟨n,hmet⟩
      have hle:hit (v x) k≤m x:=(hit_le hmet).trans hn
      have hLast: d x (hit (v x) k-1)≤d x (m x-1):=(hWk x).d_mono (by omega) (by have:=(hWk x).pos;omega)
      rw [hc x,←hd x]
      exact Icc_subset_Icc le_rfl hLast
    inj:=hInject}
  have hNoTarget(x:↥(Ico (0:ℝ) 1))(n:ℕ)(hn:n<m x):v x n≠some (some j):=by
    intro he
    obtain ⟨J,hJ,hMem⟩:=(hWk x).mem_c n hn
    have hE:J=some j:=Option.some.inj (hJ.symm.trans he)
    rw [hE] at hMem
    have hJm:closedLeaf F C.h x (c x n)∈closure (K j):=hMem
    have hlo:0≤c x n:=by rw [←hc x];exact ((hWk x).c_last hn).1
    have hhi:c x n<C.h:=((hWk x).lt _ hn).trans_le (by rw [←hd x];exact ((hWk x).c_last hn).2)
    rcases hlo.eq_or_lt with h0|h0
    · have hp:closedLeaf F C.h x 0∈Vᶜ:=by
        have H:=hStart x
        rw [hV.isOpen.frontier_eq] at H
        exact H.2
      exact hp (hNest j (by rwa [←h0] at hJm))
    · exact (hLeafU x _ ⟨h0,hhi⟩).2 hJm
  exact ⟨F,hFc,hFE,Z,fun _ _=>rfl,fun _=>rfl,hv0,hvM,fun x=>⟨hc x,hd x⟩,hWk,hNoTarget,hPas⟩


end GeneralMultibrot.ActualPlanarHarmonicSysFullWalk
