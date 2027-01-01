/- Recovery reconstruction: actual marked local monodromy, based in
the one regular sewn covering. Finite sheet labels are literal fibers. -/
module
public import GeneralMultibrot.ActualALSewnRegularCover
public import GeneralMultibrot.PrimitiveActualLocalMonodromy
public import GeneralMultibrot.PrimitivePhysicalPunctureRank
public import GeneralMultibrot.PrimitiveLocalGeneratorIndex
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveActualLocalMonodromy GeneralMultibrot.RouteOrder
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnDiscreteBase
set_option maxHeartbeats 2600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}

def localRegion (R:MarkedReturn A B ((criticalIter d c)^[t]) e) (V:Set ℂ):Set (target R):=
  {z | z.val∈V}
abbrev Sheet (w:target R):Type:=(proj R)⁻¹'{w}
variable (D:RegularData R)(w:target R)

/-- The exact marked local groups, their actual finite generators and
orbit bound. No replacement of physical monodromy by a free action. -/
structure LocalMarks where
  V:ZMod p→Set ℂ
  openV:∀i,IsOpen (V i)
  x:∀i,localRegion R (V i)
  γ:∀i,Path.Homotopic.Quotient w (x i:target R)
  L:ZMod p→Finset (Equiv.Perm (Sheet w))
  rank:∀i,(L i).card≤τ
  gen:∀i,Subgroup.closure (↑(L i):Set (Equiv.Perm (Sheet w)))=commonLocal D.cover (x i) (γ i)
  loops : ∀ (i : ZMod p) (g : Equiv.Perm (Sheet w)), g ∈ L i → g ∈ monodromyGroup D.cover w
  orb:∀(i:ZMod p) (a:Sheet w),(MulAction.orbit (commonLocal D.cover (x i) (γ i)) a).ncard≤d^τ
  primary:ZMod p→Sheet w

variable (M:LocalMarks (p:=p) (τ:=τ) D w)

def sheetAt(i:ZMod p)(a:Sheet w):source R:=
  (fiberTransport D.cover (M.γ i).symm).symm a

theorem actual_sheetAt_proj (i:ZMod p)(a:Sheet w):proj R (sheetAt D w M i a)=M.x i:=
  ((fiberTransport D.cover (M.γ i).symm).symm a).property

theorem actual_localRegion_open (i:ZMod p):IsOpen (localRegion R (M.V i)):=
  (M.openV i).preimage continuous_subtype_val

/-- Physical regular local disk labels, represented by genuine
connected components, not by a formal independent partition. -/
def diskSet(i:ZMod p)(a:Sheet w):Set (source R):=
  commonDisk D.cover (M.x i) (M.γ i) a

abbrev Disk:Type:=Σi:ZMod p,{S:Set (source R)//∃a:Sheet w,S=diskSet D w M i a}

def ov (Y:Disk D w M):ZMod p:=Y.1
def dk (i:ZMod p)(a:Sheet w):Disk D w M:=⟨i,⟨diskSet D w M i a,⟨a,rfl⟩⟩⟩

theorem over_dk(i:ZMod p)(a:Sheet w):ov D w M (dk D w M i a)=i:=rfl

theorem dk_surj(Y:Disk D w M):∃a,dk D w M (ov D w M Y) a=Y:=by
  obtain ⟨i,⟨S,a,he⟩⟩:=Y
  subst S
  exact ⟨a,rfl⟩

theorem dk_eq (i:ZMod p)(a b:Sheet w):
    dk D w M i a=dk D w M i b↔b∈MulAction.orbit (commonLocal D.cover (M.x i) (M.γ i)) a:=by
  letI : LocallyPathConnectedSpace (source R):= D.sourceOpen.locallyPathConnectedSpace
  rw[←commonDisk_eq_iff_orbit D.cover (actual_localRegion_open D w M i) (M.x i) (M.γ i) a b]
  constructor
  · intro h
    exact congrArg (fun Y:Disk D w M=>Y.2.val) h
  · intro h
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))

def deg(Y:Disk D w M):ℕ:=
  (MulAction.orbit (commonLocal D.cover (M.x (ov D w M Y)) (M.γ (ov D w M Y))) (Classical.choose (dk_surj D w M Y))).ncard

theorem deg_le(Y:Disk D w M):deg D w M Y≤d^τ:=
  M.orb _ _

/-- The global group is the actual full group, not the group generated
only by the selected local loops. -/
theorem actual_global_trans(a b:Sheet w):∃g∈monodromyGroup D.cover w,g a=b:=by
  letI:=isPathConnected_iff_pathConnectedSpace.1 D.sourcePath
  exact actual_global_transitive D.cover w a b

end GeneralMultibrot.ActualALSewnDiscreteBase
