/- Independent degree-neutral narrow reconstruction with genuinely available prerequisites; does not verify original deeper prepared chain. -/
/- Actual geometric ring from the genuine finite annular lift.
The collar has an independently chosen small positive thickness;
it does not assume the fine and enlarged radii have factor 3
separation. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
namespace GeneralMultibrot.ActualPrimitivePseudoActualRing
set_option maxHeartbeats 2500000
set_option Elab.async false
variable {r:ℝ}{X Y:Type}[TopologicalSpace X][TopologicalSpace Y]{G:Y→X}
variable (hG:IsCoveringMap G)(pr:C(Strip r,X))(L:C(Strip r,Y))(hL:∀z,G (L z)=pr z)

include hG hL in
/-- A true lifted open strip coordinate is open in the actual
covering surface. This uses only genuine local inverse charts. -/
theorem actual_lift_open (hPr:IsOpenMap pr):IsOpenMap L:=by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨e,he,heG⟩:=hG.isLocalHomeomorph (L z)
  let V:=O∩L ⁻¹' e.source
  have hVo:IsOpen V:=hO.inter (e.open_source.preimage L.continuous)
  have hVsub:pr '' V⊆e.target:=by
    rintro _ ⟨a,ha,rfl⟩
    rw [←hL,heG]
    exact e.map_source ha.2
  have hOut:IsOpen (e.symm '' (pr '' V)):=e.symm.isOpen_image_of_subset_source (hPr _ hVo) hVsub
  have hIn:L z∈e.symm '' (pr '' V):=by
    refine ⟨pr z,⟨z,⟨hz,he⟩,rfl⟩,?_⟩
    rw [←hL,heG]
    exact e.left_inv he
  have hSub:e.symm '' (pr '' V)⊆L '' O:=by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    refine ⟨a,ha.1,?_⟩
    rw [←hL,heG]
    exact (e.left_inv ha.2).symm
  exact mem_of_superset (hOut.mem_nhds hIn) hSub

def ringArg (k:ℕ)(t δ:ℝ)(x:ℝ×ℝ):ℂ:=⟨(k:ℝ)*x.1,t+δ*x.2⟩
theorem ring_arg_continuous (k:ℕ)(t δ:ℝ):Continuous (ringArg k t δ):=by
  have he:ringArg k t δ=fun x:ℝ×ℝ=>(↑((k:ℝ)*x.1):ℂ)+(↑(t+δ*x.2):ℂ)*Complex.I:=by
    funext x;apply Complex.ext <;> simp [ringArg]
  rw [he];fun_prop
theorem ring_arg_open {k:ℕ}(hk:0<k){t δ:ℝ}(hδ:0<δ):IsOpenMap (ringArg k t δ):=by
  have hk':(0:ℝ)<k:=by exact_mod_cast hk
  intro O hO
  have he:ringArg k t δ '' O=(fun z:ℂ=>(z.re/k,(z.im-t)/δ)) ⁻¹' O:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change ((k:ℝ)*x.1/k,(t+δ*x.2-t)/δ)∈O
      convert hx using 1
      ext <;> field_simp <;> ring
    · intro hz
      refine ⟨_,hz,?_⟩
      apply Complex.ext <;> simp [ringArg] <;> field_simp <;> ring
  rw [he]
  exact hO.preimage (by fun_prop)

def extended (z₀:Strip r)(z:ℂ):Y:=if hz:z∈S r then L ⟨z,hz⟩ else L z₀
theorem extended_eq (z₀:Strip r){z:ℂ}(hz:z∈S r):extended L z₀ z=L ⟨z,hz⟩:=dif_pos hz

variable {k:ℕ}{t δ:ℝ}(hk:0<k)(hδ:0<δ)(ht:δ<t)(ht':t+δ<r)
include hδ ht ht' in
theorem arg_inside (q:ℝ×ℝ)(hq:q.2∈Ioo (-1:ℝ) 1):ringArg k t δ q∈S r:=by
  change 0<t+δ*q.2 ∧ t+δ*q.2<r
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hq.1 hδ]
  · nlinarith [mul_lt_mul_of_pos_left hq.2 hδ]

/-- Exact actual two-sided boundary ring, normalized by the genuine
least positive period of its lifted annulus. -/
def actualRing (z₀:Strip r)(hOpen:IsOpenMap L)
    (hPeriod:∀(z:Strip r)(m:ℤ),L (shift ((k:ℤ)*m) z)=L z)
    (hExact:∀z w:Strip r,L z=L w→∃m:ℤ,w=shift ((k:ℤ)*m) z):
    GeneralMultibrot.RouteOrder.Ring Y where
  E q:=extended L z₀ (ringArg k t δ q)
  cont:=by
    let O:Set (ℝ×ℝ):=univ×ˢ Ioo (-1:ℝ) 1
    let f:O→Strip r:=fun q=>⟨ringArg k t δ q.val,arg_inside hδ ht ht' q.val q.property.2⟩
    have hf:Continuous f:=((ring_arg_continuous k t δ).comp continuous_subtype_val).subtype_mk _
    apply continuousOn_iff_continuous_domRestrict.2
    exact (L.continuous.comp hf).congr (fun q=>(extended_eq L z₀ (arg_inside hδ ht ht' q.val q.property.2)).symm)
  opn O hOS hO:=by
    let V:Set ℂ:=ringArg k t δ '' O
    have hV:IsOpen V:=ring_arg_open hk hδ O hO
    have hVS:V⊆S r:=by rintro _ ⟨q,hq,rfl⟩;exact arg_inside hδ ht ht' q (hOS hq).2
    have hEq:(fun q=>extended L z₀ (ringArg k t δ q)) '' O =L '' (Subtype.val ⁻¹' V : Set (Strip r)):=by
      ext z
      constructor
      · rintro ⟨q,hq,rfl⟩
        let u:Strip r:=⟨ringArg k t δ q,hVS (mem_image_of_mem _ hq)⟩
        exact ⟨u,mem_image_of_mem _ hq,(extended_eq L z₀ u.property).symm⟩
      · rintro ⟨u,hu,rfl⟩
        obtain ⟨q,hq,he⟩:=hu
        exact ⟨q,hq,(extended_eq L z₀ (arg_inside hδ ht ht' q (hOS hq).2)).trans (congrArg L (Subtype.ext he))⟩
    rw [hEq]
    exact hOpen _ (hV.preimage continuous_subtype_val)
  per s a ha:=by
    have hA:=arg_inside (k:=k) hδ ht ht' (s,a) ha
    have hA':=arg_inside (k:=k) hδ ht ht' (s+1,a) ha
    rw [extended_eq L z₀ hA',extended_eq L z₀ hA]
    have he:(⟨ringArg k t δ (s+1,a),hA'⟩:Strip r)=shift ((k:ℤ)*1) ⟨ringArg k t δ (s,a),hA⟩:=by
      apply Subtype.ext
      apply Complex.ext <;> simp [ringArg,shift] <;> ring
    rw [he,hPeriod]
  inj s s' a ha a' ha' he:=by
    have hA:=arg_inside (k:=k) hδ ht ht' (s,a) ha
    have hA':=arg_inside (k:=k) hδ ht ht' (s',a') ha'
    rw [extended_eq L z₀ hA,extended_eq L z₀ hA'] at he
    obtain ⟨m,hm⟩:=hExact _ _ he
    have hre:=congrArg (fun z:Strip r=>z.val.re) hm
    have him:=congrArg (fun z:Strip r=>z.val.im) hm
    simp [ringArg,shift] at hre him
    have hk':(0:ℝ)<k:=by exact_mod_cast hk
    refine ⟨?_,m,?_⟩
    · exact (him.resolve_right hδ.ne').symm
    · apply mul_left_cancel₀ hk'.ne'
      rw [mul_add,hre]

end GeneralMultibrot.ActualPrimitivePseudoActualRing
