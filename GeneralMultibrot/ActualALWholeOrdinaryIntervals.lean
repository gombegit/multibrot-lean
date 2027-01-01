/- A whole ordinary end line in the common universal
upper half-plane has an OPEN real interval of finite marks.
Any two such entire intervals are disjoint or equal, and
equality preserves the actual end identity and exact integer
deck. This uses the actual ordinary boundary lifts, not
mere equality of physical landing vertices. Recovered
source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.CanonicalCoherentSideMarkers
public import GeneralMultibrot.CanonicalAccessibleSideSelection

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2100000

theorem actual_AL_whole_ordinary_open_interval {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){base e:ι}
    {T T':ℂ→ℂ}(L:Lift (P e) (P base) (h e) (h base) T T'):
    IsOpen (range (hpEndMark H L))∧Convex ℝ (range (hpEndMark H L)):=by
  obtain ⟨hc,hm⟩:=hpEndMark_order H L
  refine ⟨?_,(isPreconnected_range hc).convex⟩
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,rfl⟩
  have hI:Ioo (hpEndMark H L (x-1)) (hpEndMark H L (x+1))∈𝓝 (hpEndMark H L x):=
    Ioo_mem_nhds (hm (by linarith)) (hm (by linarith))
  refine mem_of_superset hI ?_
  rw [←hc.image_Ioo_of_strictMono hm]
  exact image_subset_range _ _

theorem actual_AL_whole_ordinary_overlap {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){base e f:ι}
    {T T' U U':ℂ→ℂ}(L:Lift (P e) (P base) (h e) (h base) T T')
    (M:Lift (P f) (P base) (h f) (h base) U U'):
    Disjoint (range (hpEndMark H L)) (range (hpEndMark H M))∨
      (e=f∧range (hpEndMark H L)=range (hpEndMark H M)):=by
  by_cases h:Disjoint (range (hpEndMark H L)) (range (hpEndMark H M))
  · exact Or.inl h
  · obtain ⟨z,⟨x,hx⟩,⟨y,hy⟩⟩:=not_disjoint_iff.mp h
    let A:HPOrdinaryPoint H base z:=⟨e,T,T',L,x,by rw [←hx];exact (hpEndOrdinaryPoint H L x).nz,
      by rw [←hx];exact (hpEndOrdinaryPoint H L x).lim⟩
    let B:HPOrdinaryPoint H base z:=⟨f,U,U',M,y,by rw [←hy];exact (hpEndOrdinaryPoint H M y).nz,
      by rw [←hy];exact (hpEndOrdinaryPoint H M y).lim⟩
    obtain ⟨he,n,_,hn⟩:=actual_shared_HP_ordinary_point H A B
    have hEF:e=f:=he
    subst f
    have hShift:∀x:ℝ,hpEndMark H L x=hpEndMark H M (x+n):=
      fun x=>hpEndMark_shift_eq H L M n hn x
    right
    refine ⟨rfl,?_⟩
    ext z
    constructor
    · rintro ⟨x,rfl⟩;exact ⟨x+n,(hShift x).symm⟩
    · rintro ⟨x,rfl⟩
      refine ⟨x-n,?_⟩
      rw [hShift]
      congr 1;ring

end GeneralMultibrot.ActualALMeasuredSelection
