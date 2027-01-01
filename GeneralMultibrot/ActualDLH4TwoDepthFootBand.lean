/-
One reference and one canonical width-one base interval, shared
by the two actual relative depths. The short-depth old foot
interval either has a signed spiral (the SAME sign and adjacent
offset for every selected pair of marks) or implies a bounded
canonical ordinary displacement. The latter transports to
EVERY independently chosen longer native old ring by exact
integer degree-one marking. No affine approximation to any
real ordinary lift is used. Source recovery, unchecked.
-/
module
public import GeneralMultibrot.ActualDLH4SameSourceReturnGerm
public import GeneralMultibrot.ActualDLH4ReferencePinning
public import GeneralMultibrot.ActualDLH4FootBandCases
public import GeneralMultibrot.ActualDLLaggedPhysicalRecord
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLLaggedPhysicalRecord
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- True canonical selected near/far return marks both lie in one
width-one base interval of the SAME original full marked rectangle.
The actual selected source gap need not itself be an original
physical target vertical. -/
theorem actual_lagged_selected_marks_in_base_interval
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {HT:Sys YT N' Q k}{a:Arc P h}{b:Arc Q k}{F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))(M:MarkedFlower HT b)
    {T:Set ℝ}(hW:5<M.R.W)(hT:T⊆Ioo 0 (M.R.W-2))
    {v:T→ℝ→ℂ}{s:T→ℝ}
    (G:∀x:T,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=v x) C M (s x)):
    ∃l r:ℝ,l<r∧r-l≤1∧M.lower l=1∧M.lower r=M.R.W-1∧
      ∀x:T,C.b ((G x).β.path 0).re∈Ioo l r∧
        ∀u:ℝ,M.lower u=(x:ℝ)+1→u∈Ioo l r:=by
  obtain ⟨l,r,hl,hr,hlr,hSpan,hI⟩:=actual_marked_core_base_interval M hW
  refine ⟨l,r,hlr,hSpan,hl,hr,fun x=>?_⟩
  exact ⟨(hI _).mp ⟨by linarith [(G x).cornerLeft],by linarith [(G x).cornerRight]⟩,
    fun u hu=>(hI _).mp ⟨by rw[hu];linarith [(hT x.property).1],by rw[hu];linarith [(hT x.property).2]⟩⟩

/-- An actual canonical base interval and one true paired reference
yield a global branch choice before considering individual completed
earlier prefixes. If bounded at short depth then ALL canonical
marks have displacement at most 18, including labels whose
earlier lifts might escape. -/
theorem actual_short_depth_band_or_spiral {E S ν:ℝ→ℝ}
    (hE:StrictMono E)(hEs:Surjective E)(hEp:∀x,E (x+1)=E x+1)
    (hS:StrictMono S)(hSs:Surjective S)(hSp:∀x,S (x+1)=S x+1)
    {l r u₀ x₀ η₀:ℝ}(hlr:l<r)(hWidth:r-l≤1){j:ℤ}
    (hRefOld:S x₀=E u₀)(hRefRet:E u₀=S (ν η₀)+j):
    (∀u∈Ioo l r,|u-u₀|≤(18:ℝ))∨
    ((∀x η u v:ℝ,u∈Ioo l r→v∈Ioo l r→S x=E u→E v=S (ν η)+j→
          17<x-x₀∧ν η-ν η₀≤x-x₀+1)∨
      (∀x η u v:ℝ,u∈Ioo l r→v∈Ioo l r→S x=E u→E v=S (ν η)+j→
          x-x₀< -17∧x-x₀-1≤ν η-ν η₀)):=by
  let g:ℝ→ℝ:=(hE.orderIsoOfSurjective E hEs).symm∘S
  have gm:StrictMono g:=(hE.orderIsoOfSurjective E hEs).symm.strictMono.comp hS
  have gs:Surjective g:=(hE.orderIsoOfSurjective E hEs).symm.surjective.comp hSs
  have he(x:ℝ):E (g x)=S x:=(hE.orderIsoOfSurjective E hEs).apply_symm_apply _
  have gp:∀x,g (x+1)=g x+1:=by
    intro x;apply hE.injective;rw[he,hEp,he,hSp]
  have hGu:g x₀=u₀:=hE.injective ((he x₀).trans hRefOld)
  have hSperiod:∀x:ℝ,∀n:ℤ,S (x+n)=S x+n:=fun x n=>by
    simpa using actual_real_return_integer_period (D:=1) (ν:=S) (by simpa using hSp) x n
  have hX:x₀=ν η₀+j:=hS.injective (by rw[hSperiod,hRefOld,hRefRet])
  obtain ⟨a,b,ha,hb,hab,hW,hI,hCase⟩:=actual_H4_transport_base_interval gm gs gp hlr hWidth x₀
  rcases hCase with hBound|hPos|hNeg
  · left
    intro u hu
    obtain ⟨x,hx⟩:=gs u
    have hBand: x-x₀∈Ioo a b:=(hI _).mp (hx.symm ▸ hu)
    have hAbs:|x-x₀|≤(18:ℝ):=abs_le.mpr ⟨by linarith [hBand.1,hBound.1],by linarith [hBand.2,hBound.2]⟩
    have hTransfer:|g x-g x₀|≤(18:ℝ):=by
      exact (actual_integer_band_under_real_degree_one gm gp x x₀ 18).mpr hAbs
    rwa [hx,hGu] at hTransfer
  · right;left
    intro x η u v hu hv hx hy
    have hGu':g x=u:=hE.injective (by rw[he,hx])
    have hGv':g (ν η+j)=v:=hE.injective (by rw[he,hSperiod,hy])
    have hXband: x-x₀∈Ioo a b:=(hI _).mp (hGu'.symm ▸ hu)
    have hYband: ν η+j-x₀∈Ioo a b:=(hI _).mp (hGv'.symm ▸ hv)
    rw [show ν η+(j:ℝ)-x₀=ν η-ν η₀ by rw[hX];ring] at hYband
    exact ⟨hPos.trans hXband.1,by linarith [hYband.2,hXband.1]⟩
  · right;right
    intro x η u v hu hv hx hy
    have hGu':g x=u:=hE.injective (by rw[he,hx])
    have hGv':g (ν η+j)=v:=hE.injective (by rw[he,hSperiod,hy])
    have hXband: x-x₀∈Ioo a b:=(hI _).mp (hGu'.symm ▸ hu)
    have hYband: ν η+j-x₀∈Ioo a b:=(hI _).mp (hGv'.symm ▸ hv)
    rw [show ν η+(j:ℝ)-x₀=ν η-ν η₀ by rw[hX];ring] at hYband
    exact ⟨hXband.2.trans hNeg,by linarith [hYband.1,hXband.2]⟩

/-- The bounded short-depth canonical case transfers to any
longer native old ring, with its own exact degree-one real
marks and native returned ordinary germ, using the SAME
canonical reference mark u₀ and base interval. -/
theorem actual_long_depth_bounded_foot_band {E S ν:ℝ→ℝ}
    (hE:StrictMono E)(hEp:∀x,E (x+1)=E x+1)
    (hS:StrictMono S)(hSp:∀x,S (x+1)=S x+1)
    {l r u₀ x₀ η₀:ℝ}{j:ℤ}
    (hRefOld:S x₀=E u₀)(hRefRet:E u₀=S (ν η₀)+j)
    (hBand:∀u∈Ioo l r,|u-u₀|≤(18:ℝ)):
    ∀x η u v:ℝ,u∈Ioo l r→v∈Ioo l r→S x=E u→E v=S (ν η)+j→
      |x-x₀|≤(18:ℝ)∧|ν η-ν η₀|≤(18:ℝ):=by
  intro x η u v hu hv hx hy
  have hX:|E u-E u₀|≤(18:ℝ):=(actual_integer_band_under_real_degree_one hE hEp u u₀ 18).mpr (hBand u hu)
  have hY:|E v-E u₀|≤(18:ℝ):=(actual_integer_band_under_real_degree_one hE hEp v u₀ 18).mpr (hBand v hv)
  rw [←hx,←hRefOld] at hX
  rw [hy,hRefRet,show S (ν η)+(j:ℝ)-(S (ν η₀)+j)=S (ν η)-S (ν η₀) by ring] at hY
  exact ⟨(actual_integer_band_under_real_degree_one hS hSp x x₀ 18).mp hX,
    (actual_integer_band_under_real_degree_one hS hSp (ν η) (ν η₀) 18).mp hY⟩

/-- Exact reference return lower pin from the two actual selected
proper reference paths yields the native real normalization.
The SAME reference target ζ can be retained for both depths. -/
theorem actual_native_reference_center
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YT N' Q k)(a:Arc P h)(b:Arc Q k){F:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (D:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C.T z)=D.T (a.T z))
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (hPhys:∀t∈Ioo (0:I) 1,Q b.e (ζ.path t)=F (P a.e (π.path t)))
    {E S T U ν:ℝ→ℝ}{j:ℤ}{x₀ η₀:ℝ}
    (hRefOld:S x₀=E (ζ.path 0).re)(hRefNew:T ((π.path 0).re)=U η₀)
    (hRet:∀v η:ℝ,T v=U η→E (C.b v)=S (ν η)+j):
    E (ζ.path 0).re=S (ν η₀)+j:=by
  have hPin:=actual_H4_reference_mark_pinned HS HT a b C D hSq π ζ hPhys
  rw [←hPin]
  exact hRet _ _ hRefNew

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
