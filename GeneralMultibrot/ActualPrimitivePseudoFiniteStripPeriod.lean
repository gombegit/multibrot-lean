/- Independent degree-neutral narrow reconstruction with genuinely available prerequisites; does not verify original deeper prepared chain. -/
/- Degree-neutral finite-cover period of a literal lifted
low annular strip. Adapted mathematical argument from Kurik
MLC/SurfaceCoverH.lean Lf.per at pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
The exact period and complete fiber equation of the lifted annulus
are derived from true finite fibers and covering uniqueness. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoNestedIslandCover
public import GeneralMultibrot.CanonicalQuadCore
public import GeneralMultibrot.RouteOrderC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {r:ℝ}
abbrev Strip (r:ℝ):=↥(S r)
def shift (k:ℤ)(z:Strip r):Strip r:=⟨z.val+(k:ℂ),by simpa [S] using z.property⟩
theorem shift_continuous (k:ℤ):Continuous (shift (r:=r) k):=
  (continuous_subtype_val.add continuous_const).subtype_mk _
@[simp] theorem shift_zero (z:Strip r):shift 0 z=z:=by apply Subtype.ext;simp [shift]
theorem shift_add (n m:ℤ)(z:Strip r):shift n (shift m z)=shift (m+n) z:=by
  apply Subtype.ext
  change z.val+(m:ℂ)+(n:ℂ)=z.val+((m+n:ℤ):ℂ)
  push_cast
  ring

variable {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]{G:Y→X}(hG:IsCoveringMap G)
variable (pr:C(Strip r,X))(L:C(Strip r,Y))
variable (hL:∀z,G (L z)=pr z)
variable (hPer:∀n:ℤ,∀z,pr (shift n z)=pr z)

include hG hL hPer in
/-- Agreement of one true lifted integer translate anywhere forces
its global equality with the original lift. -/
theorem period_at (z:Strip r)(n:ℤ)(he:L (shift n z)=L z):∀v,L (shift n v)=L v:=by
  letI:PreconnectedSpace (Strip r):=isPreconnected_iff_preconnectedSpace.1
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt r)).isPreconnected
  have eq:=hG.eq_of_comp_eq (L.continuous.comp (shift_continuous n)) L.continuous
    (funext fun v=>(hL (shift n v)).trans ((hPer n v).trans (hL v).symm)) z he
  exact congrFun eq

include hG hL hPer in
theorem period_exists (z:Strip r)(hFin:(G ⁻¹' {pr z}).Finite):
    ∃k:ℕ,0<k∧L (shift (k:ℤ) z)=L z:=by
  let f:ℕ→Y:=fun k=>L (shift (k:ℤ) z)
  have hRange:range f⊆G ⁻¹' {pr z}:=by rintro _ ⟨k,rfl⟩;exact (hL _).trans (hPer _ _)
  have hn:¬Injective f:=fun hi=>(Set.infinite_range_of_injective hi) (hFin.subset hRange)
  obtain ⟨a,b,he,hne⟩:=Function.not_injective_iff.1 hn
  have hA:∀(a b:ℕ),a<b→f a=f b→∃k:ℕ,0<k∧L (shift (k:ℤ) z)=L z:=by
    intro a b hab he
    let k:=b-a
    have hk:0<k:=Nat.sub_pos_of_lt hab
    have hShift:shift (k:ℤ) (shift (a:ℤ) z)=shift (b:ℤ) z:=by
      rw [shift_add]
      congr 1
      dsimp [k]
      omega
    have hEq:L (shift (k:ℤ) (shift (a:ℤ) z))=L (shift (a:ℤ) z):=by rw [hShift];exact he.symm
    exact ⟨k,hk,period_at hG pr L hL hPer (shift (a:ℤ) z) (k:ℤ) hEq z⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact hA a b h he
  · exact hA b a h he.symm

include hG hL hPer in
/-- The least positive period of the actual strip lift, and the
complete exact fibers of the lift. This is a cyclic annular cover,
not a free family of integer shift labels. -/
theorem actual_exact_lift_period (z:Strip r)(hFin:(G ⁻¹' {pr z}).Finite)
    (hExact:∀v w:Strip r,pr v=pr w→∃n:ℤ,w=shift n v):
    ∃k:ℕ,0<k∧
      (∀(v:Strip r)(n:ℤ),L (shift ((k:ℤ)*n) v)=L v)∧
      ∀v w:Strip r,L v=L w→∃n:ℤ,w=shift ((k:ℤ)*n) v:=by
  classical
  let hex:=period_exists hG pr L hL hPer z hFin
  let k:=Nat.find hex
  obtain ⟨hk,hkEq⟩:=Nat.find_spec hex
  have hOne:∀v,L (shift (k:ℤ) v)=L v:=period_at hG pr L hL hPer z (k:ℤ) hkEq
  have hNat:∀(n:ℕ)(v:Strip r),L (shift ((k:ℤ)*(n:ℤ)) v)=L v:=by
    intro n
    induction n with
    | zero=>intro v;simp
    | succ n ih=>
      intro v
      have he:(k:ℤ)*((n+1:ℕ):ℤ)=(k:ℤ)*(n:ℤ)+(k:ℤ):=by push_cast;ring
      rw [he,←shift_add]
      exact (hOne _).trans (ih v)
  have hInt:∀(v:Strip r)(n:ℤ),L (shift ((k:ℤ)*n) v)=L v:=by
    intro v n
    obtain ⟨j,rfl|rfl⟩:=n.eq_nat_or_neg
    · exact hNat j v
    · have he:=hNat j (shift ((k:ℤ)*(-(j:ℤ))) v)
      rw [shift_add,show (k:ℤ)*(-(j:ℤ))+(k:ℤ)*(j:ℤ)=0 by ring,shift_zero] at he
      exact he.symm
  refine ⟨k,hk,hInt,?_⟩
  intro v w he
  obtain ⟨n,hn⟩:=hExact v w ((hL v).symm.trans ((congrArg G he).trans (hL w)))
  have hnPer:∀a,L (shift n a)=L a:=period_at hG pr L hL hPer v n (by rw [←hn];exact he.symm)
  have hkZ:0<(k:ℤ):=by exact_mod_cast hk
  have hRem:0≤n%(k:ℤ):=Int.emod_nonneg _ hkZ.ne'
  have hRemLt:n%(k:ℤ)<(k:ℤ):=Int.emod_lt_of_pos _ hkZ
  have heRem:n%(k:ℤ)=n+(k:ℤ)*(-(n/(k:ℤ))):=by rw [Int.emod_def];ring
  have hRemPer:L (shift (n%(k:ℤ)) z)=L z:=by
    rw [heRem,←shift_add]
    exact (hInt (shift n z) (-(n/(k:ℤ)))).trans (hnPer z)
  have hZero:n%(k:ℤ)=0:=by
    by_contra hnz
    have hnNatPos:0<(n%(k:ℤ)).toNat:=by omega
    have hnNatLt:(n%(k:ℤ)).toNat<k:=by omega
    have hnNat:(↑(n%(k:ℤ)).toNat:ℤ)=n%(k:ℤ):=Int.toNat_of_nonneg hRem
    have hN:L (shift (↑(n%(k:ℤ)).toNat:ℤ) z)=L z:=by rwa [hnNat]
    exact Nat.find_min hex (show (n%(k:ℤ)).toNat<Nat.find hex from hnNatLt) ⟨hnNatPos,hN⟩
  obtain ⟨j,hj⟩:=Int.dvd_of_emod_eq_zero hZero
  exact ⟨j,by rw [←hj];exact hn⟩

end GeneralMultibrot.ActualPrimitivePseudoFiniteStripPeriod
