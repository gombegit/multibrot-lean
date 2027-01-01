/- Continuous radial collar compression for literal two-sided
surface rings. It fixes the circle and the complement of a compact
thin positive collar, and collapses one quarter of the positive
collar at time one. This is used to transport a proper interior
homotopy to a relative closed crosscut homotopy without assuming
that the proper homotopy continuously extends to the physical
boundary. -/
module
public import GeneralMultibrot.RouteOrderG
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped unitInterval Classical
open GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.PrimitiveRingCompression
set_option maxHeartbeats 2200000
variable {X:Type}[TopologicalSpace X][T2Space X](C:GeneralMultibrot.RouteOrder.Ring X)
def Dom:Set (ℝ×ℝ):=univ×ˢ Ioo (-1:ℝ) 1
def band:Set X:=C.E '' Dom
theorem dom_open:IsOpen Dom:=isOpen_univ.prod isOpen_Ioo
theorem band_open:IsOpen (band C):=C.opn _ Subset.rfl dom_open

def Esub:Dom→band C:=fun z=>⟨C.E z.val,mem_image_of_mem _ z.property⟩
theorem Esub_quotient:IsOpenQuotientMap (Esub C):=by
  refine ⟨?_,(continuousOn_iff_continuous_domRestrict.1 C.cont).subtype_mk _,?_⟩
  · rintro ⟨z,⟨a,ha,rfl⟩⟩;exact ⟨⟨a,ha⟩,rfl⟩
  · intro O hO
    let U:Set (ℝ×ℝ):=Subtype.val '' O
    have hU:IsOpen U:=dom_open.isOpenMap_subtype_val _ hO
    have hUd:U⊆Dom:=by rintro _ ⟨u,hu,rfl⟩;exact u.property
    have he:(Esub C) '' O=Subtype.val ⁻¹' (C.E '' U):=by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z.val,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨z,⟨v,hv,rfl⟩,he⟩;exact ⟨v,hv,Subtype.ext he⟩
    rw [he]
    exact (C.opn U hUd hU).preimage continuous_subtype_val

theorem per_int (x:ℝ)(r:ℝ)(hr:r∈Ioo (-1:ℝ) 1)(n:ℤ):
    C.E (x+(n:ℝ),r)=C.E (x,r):=by
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    have h:=C.per (x+(n:ℝ)) r hr
    push_cast
    rw [←add_assoc,h]
    simpa only [Int.cast_natCast] using ih
  | pred n ih=>
    have h:=C.per (x+(↑(-(n:ℤ)-1):ℝ)) r hr
    have he:x+(↑(-(n:ℤ)-1):ℝ)+1=x+↑(-(n:ℤ)):=
      by push_cast;ring
    rw [he,ih] at h
    exact h.symm

/-- The one-quarter collar compression is zero on 0≤r≤1/4 at
time one and fixes r≤0 or r≥1/2. -/
def crush (s:unitInterval)(r:ℝ):ℝ:=r-(s:ℝ)*min (max r 0) (max (1/2-r) 0)
theorem crush_cont:Continuous (fun z:unitInterval×ℝ=>crush z.1 z.2):=by unfold crush;fun_prop
theorem crush_fixed {s:unitInterval}{r:ℝ}(h:r≤0∨1/2≤r):crush s r=r:=by
  rcases h with h|h
  · simp [crush,max_eq_right h, min_eq_left (le_max_right _ _)]
  · have h' : 1/2-r≤0:=sub_nonpos.2 h
    rw [crush,max_eq_right h',min_eq_right (le_max_right _ _)]
    simp
theorem crush_zero (r:ℝ):crush 0 r=r:=by simp [crush]
theorem crush_one_small {r:ℝ}(h0:0≤r)(h1:r≤1/4):crush 1 r=0:=by
  rw [crush,max_eq_left h0,max_eq_left (by linarith : 0≤1/2-r),min_eq_left (by linarith : r≤1/2-r)]
  simp
theorem crush_nonneg (s:unitInterval){r:ℝ}(hr:0≤r):0≤crush s r:=by
  have ha:0≤min (max r 0) (max (1/2-r) 0):=le_min (le_max_right _ _) (le_max_right _ _)
  have hb:min (max r 0) (max (1/2-r) 0)≤r:=(min_le_left _ _).trans_eq (max_eq_left hr)
  have hc:0≤(s:ℝ):=s.property.1
  unfold crush
  nlinarith [mul_nonneg (sub_nonneg.2 s.property.2) ha]
theorem crush_lt (s:unitInterval){r:ℝ}(hr:r∈Ioo (-1:ℝ) 1):crush s r∈Ioo (-1:ℝ) 1:=by
  by_cases h:r≤0
  · rw [crush_fixed (Or.inl h)];exact hr
  · refine ⟨lt_of_lt_of_le (by norm_num) (crush_nonneg s (le_of_not_ge h)),?_⟩
    have hn:0≤min (max r 0) (max (1/2-r) 0):=le_min (le_max_right _ _) (le_max_right _ _)
    unfold crush
    exact (sub_le_self _ (mul_nonneg s.property.1 hn)).trans_lt hr.2

def compress (s:unitInterval)(x:X):X:=if hx:x∈band C then
    C.E ((hx.choose).1,crush s (hx.choose).2) else x

theorem compress_repr (s:unitInterval)(x r:ℝ)(hr:r∈Ioo (-1:ℝ) 1):
    compress C s (C.E (x,r))=C.E (x,crush s r):=by
  have hB:C.E (x,r)∈band C:=⟨(x,r),⟨trivial,hr⟩,rfl⟩
  let q:=hB.choose
  have hq:q∈Dom:=hB.choose_spec.1
  have he:C.E q=C.E (x,r):=hB.choose_spec.2
  obtain ⟨hEq,n,hn⟩:=C.inj q.1 x q.2 hq.2 r hr he
  rw [compress,dif_pos hB]
  change C.E (q.1,crush s q.2)=C.E (x,crush s r)
  rw [hEq,hn,per_int C q.1 _ (crush_lt s hr) n]

/-- The joint physical radial compression is continuous on the
whole actual open ring image by its true open quotient map. -/
theorem compress_band_continuous:Continuous (fun z:unitInterval×band C=>compress C z.1 z.2.val):=by
  have hQ:IsOpenQuotientMap (Prod.map (id:unitInterval→unitInterval) (Esub C)):=
    IsOpenQuotientMap.id.prodMap (Esub_quotient C)
  rw [←hQ.continuous_comp_iff]
  have he:(fun z:unitInterval×band C=>compress C z.1 z.2.val) ∘ Prod.map id (Esub C)=
      (fun z:unitInterval×Dom=>C.E (z.2.val.1,crush z.1 z.2.val.2)):=by
    funext z
    exact compress_repr C z.1 z.2.val.1 z.2.val.2 z.2.property.2
  rw [he]
  refine C.cont.comp_continuous ?_ (fun z=>⟨trivial,crush_lt _ z.2.property.2⟩)
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
    (crush_cont.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))

def support:Set X:=C.E '' (Icc (0:ℝ) 1×ˢ Icc (0:ℝ) (1/2))
theorem support_sub:support C⊆band C:=by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩,rfl⟩
theorem support_closed:IsClosed (support C):=by
  exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (C.cont.mono (fun z hz=>⟨trivial,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩))).isClosed

theorem compress_off_support (s:unitInterval)(x:X)(hx:x∉support C):compress C s x=x:=by
  by_cases hb:x∈band C
  · obtain ⟨q,hq,rfl⟩:=hb
    rw [compress_repr C s q.1 q.2 hq.2]
    by_cases hsmall:q.2≤0∨1/2≤q.2
    · rw [crush_fixed hsmall]
    · push_neg at hsmall
      exfalso
      apply hx
      refine ⟨(Int.fract q.1,q.2),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,⟨hsmall.1.le,hsmall.2.le⟩⟩,?_⟩
      have he : C.E (Int.fract q.1 + (⌊q.1⌋:ℤ),q.2) = C.E (Int.fract q.1,q.2) := per_int C _ _ hq.2 _
      rw [Int.fract_add_floor] at he
      exact he.symm
  · rw [compress,dif_neg hb]

theorem compress_continuous:Continuous (fun p:unitInterval×X=>compress C p.1 p.2):=by
  have hB:IsOpen (univ×ˢ band C:Set (unitInterval×X)):=isOpen_univ.prod (band_open C)
  have hK:IsOpen (univ×ˢ (support C)ᶜ:Set (unitInterval×X)):=isOpen_univ.prod (support_closed C).isOpen_compl
  have hCov:(univ×ˢ band C)∪(univ×ˢ (support C)ᶜ)= (univ:Set (unitInterval×X)):=by
    ext x
    simp only [mem_union,mem_prod,mem_univ,true_and,mem_compl_iff,iff_true]
    by_cases hx:x.2∈band C
    · exact Or.inl hx
    · exact Or.inr (fun h=>hx (support_sub C h))
  have hcB:ContinuousOn (fun p:unitInterval×X=>compress C p.1 p.2) (univ×ˢ band C):=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (compress_band_continuous C).comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun z=>z.property.2)))
  have hcK:ContinuousOn (fun p:unitInterval×X=>compress C p.1 p.2) (univ×ˢ (support C)ᶜ):=
    continuous_snd.continuousOn.congr (fun z hz=>(compress_off_support C z.1 z.2 hz.2))
  rw [←continuousOn_univ,←hCov]
  exact hcB.union_of_isOpen hcK hB hK

theorem compress_zero (x:X):compress C 0 x=x:=by
  by_cases h:x∈band C
  · obtain ⟨q,hq,rfl⟩:=h
    rw [compress_repr C _ _ _ hq.2,crush_zero]
  · rw [compress,dif_neg h]
theorem compress_circle_fixed (s:unitInterval){x:X}(hx:x∈range C.c):compress C s x=x:=by
  obtain ⟨a,rfl⟩:=hx
  rw [show C.c a=C.E (a,0) from rfl,compress_repr C _ _ _ (by norm_num),crush_fixed (Or.inl le_rfl)]
theorem compress_preserves_side {V:Set X}(hS:Side V C)(s:unitInterval){x:X}(hx:x∈V):compress C s x∈V:=by
  by_cases h:x∈band C
  · obtain ⟨q,hq,rfl⟩:=h
    rw [compress_repr C _ _ _ hq.2]
    exact (hS _ _ (crush_lt _ hq.2)).2 (crush_nonneg _ ((hS _ _ hq.2).1 hx))
  · simpa [compress,h] using hx
theorem compress_low_to_circle (a r:ℝ)(h0:0≤r)(h1:r≤1/4):
    compress C 1 (C.E (a,r))∈range C.c:=by
  rw [compress_repr C _ _ _ ⟨by linarith,by linarith⟩,crush_one_small h0 h1]
  exact mem_range_self a
end GeneralMultibrot.PrimitiveRingCompression
