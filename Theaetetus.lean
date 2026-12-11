-- The scalar layer: the analytic primitive and θ
module

public import Theaetetus.SectorAction
public import Theaetetus.Theta

-- The Gibbs bridge: termwise derivatives of the primitive
public import Theaetetus.Gibbs

-- The functional equation: the reflection law differentiated
public import Theaetetus.FunctionalEquation

-- The fluctuation inequality: Fact 1 at large coupling
public import Theaetetus.Fluctuation

-- The refined log-convexity: the strict rectangle inequality at rank one
public import Theaetetus.LogConvexity

-- The field defect and the annihilation of affine log weights
public import Theaetetus.FieldDefect

-- The rank-one defect on the divisibility lattice, and its witness
public import Theaetetus.Defect
public import Theaetetus.Witness

-- The reflection law: duality as a weight-zero symmetry of the defect
public import Theaetetus.Duality

-- The sign at (2, 3), all scales: the birth certificate
public import Theaetetus.Sign

-- The sign closed at rank one: strict submodularity at every incomparable pair
public import Theaetetus.Submodular

-- The coarse midpoint inequality: the sign's b → a limit
public import Theaetetus.Midpoint

-- The sign for diagonal forms, every rank: orthogonal sums add defects
public import Theaetetus.Diagonal

-- The strict rectangle inequality for diagonal forms: curvature is inherited
public import Theaetetus.DiagonalCurvature

-- The defect as conditional association of divisibility events
public import Theaetetus.Factorization

-- The prime pairing, its bounds, and saturation at the base
public import Theaetetus.Pairing

-- The kernel interface: quadratic forms on finite prime sets
public import Theaetetus.Kernel

-- The deep-scale limit: the normalized pairing asymptotic
public import Theaetetus.LargeScale

-- The large-scale chamber: saturation flattens the kernel
public import Theaetetus.Flattening

-- The small-scale chamber: no three primes stay CND
public import Theaetetus.SmallScale

-- The star obstruction: no uniform deficit-PSD threshold
public import Theaetetus.StarObstruction

-- Residue complexity as a polymatroid-like rank function
public import Theaetetus.RankFunction

-- The graph substrate, the theta instance, and the ℤ-homology spine
public import Theaetetus.IncidenceGraph
public import Theaetetus.ThetaGraph
public import Theaetetus.GraphHomology

-- The matrix quadratic layer and the Gaussian periodization bound
public import Theaetetus.QuadraticAction
public import Theaetetus.Periodization

-- Certified coercivity: the least Gram eigenvalue and the dominance certificate
public import Theaetetus.Certification

-- Certified Boltzmann tails: the box truncation error, dominated
public import Theaetetus.Tails

-- Certified shell counts: energy sublevels confined to boxes
public import Theaetetus.Shells

-- Higher-rank defect duality: reflection through the dual Gram
public import Theaetetus.GramDuality

-- The shifted Gaussian mass and its lattice decompositions
public import Theaetetus.ShiftedMass

-- Fiber products and Boltzmann coarse-graining
public import Theaetetus.Pullback
public import Theaetetus.CoarseGrain

-- The priced carrier: Gram data, lattice actions, periods, the class action
public import Theaetetus.GramData
public import Theaetetus.LatticeAction
public import Theaetetus.Periods
public import Theaetetus.Carrier

-- Concrete carriers: the cycle and theta lattice bases
public import Theaetetus.GraphInstances

-- The residue tower: reductions, residue actions, tower maps
public import Theaetetus.Tower

-- The defect on the tower: the cross-ratio law, CRT, the C₃ bridge
public import Theaetetus.CrossRatio

-- The abstract partition tower: the interface behind the classification
public import Theaetetus.PartitionTower

-- Spectral peeling: the least energy and its multiplicity from the samples
public import Theaetetus.Peeling

-- The zero-defect classification: lattices, carriers, and C₃'s kernel
public import Theaetetus.Classification

-- Intrinsic defect duality: the lattice and its dual
public import Theaetetus.LatticeDuality

-- Higher-rank curvature: the mean-energy and curvature reflections
public import Theaetetus.GramCurvature

-- Positive correlation and the sign of the defect
public import Theaetetus.Correlation

-- The equality cases of the correlation inequalities
public import Theaetetus.CorrelationEquality

-- The Fourier form of the two-grid reflection criterion
public import Theaetetus.ReflectionFourier

-- The strict maximum of the shifted Gaussian mass, and its reach on
-- the two-grid criterion
public import Theaetetus.MassMaximum

-- Separation of the parity feature vectors: conditional coprime
-- rigidity, and its failure on decomposable forms
public import Theaetetus.ParitySeparation

-- The real Gaussian core: separation reduced to the even part of the
-- logarithmic mass
public import Theaetetus.EvenPartSeparation

-- The torus Fourier coefficients of the logarithmic mass, and the
-- finite frequency certificate
public import Theaetetus.LogMassFourier

-- The cluster normalization of the logarithmic mass, and its
-- truncation estimate in the sparse-dual regime
public import Theaetetus.ClusterExpansion

-- The cluster expansion read on Fourier coefficients: convolution
-- powers and the finite cluster approximation
public import Theaetetus.ClusterCoefficient

-- The resolution metric: the join kernel of the normalized field
public import Theaetetus.ResolutionMetric

-- The pairing as a sampled defect matrix: the chambers in Descent's
-- definiteness vocabulary, and the base point that forbids CND
public import Theaetetus.DefinitenessBridge

-- The scale asymptotics of a Gram Boltzmann sum
public import Theaetetus.GramAsymptotics

-- The Gaussian mass ratio at a finite-index inclusion
public import Theaetetus.FiniteIndex

-- The pairwise boundary of the sublattice field
public import Theaetetus.SublatticeAsymptotics

-- The orthogonal sum: partition functions multiply, defects add
public import Theaetetus.OrthogonalSum

-- The arithmetic realization of the abstract defect calculus, and
-- the coprime telescope of its corrected orders
public import Theaetetus.HigherInteraction

-- The Gaussian diamond: irreducible order-three interaction on the
-- non-distributive carrier of sublattices of ℤ²
public import Theaetetus.SublatticeDiamond

-- Scalar bounds and the rank-two witness on the theta graph
public import Theaetetus.ThetaBounds
public import Theaetetus.RankTwo

-- Coset duality: the shifted and classwise defects reflect onto the
-- character-twisted dual Boltzmann sums
public import Theaetetus.CosetDuality

-- The classwise defect has no sign: the odd class of ℤ/2ℤ
public import Theaetetus.CosetSign

-- Coset separation: the mod-2 residue datum separates a theta-equivalent
-- quaternary pair, and class pairs are an isometry invariant
public import Theaetetus.CosetSeparation

-- Class pairs are degree-two Siegel data
public import Theaetetus.SiegelDegree

-- Frames: energy-four classes of even lattices, and the separation of
-- E8 ⊕ E8 from D16⁺
public import Theaetetus.FrameSeparation

-- Class tuples are Siegel data in every degree; degree 17 separates
-- E8 ⊕ E8 from D16⁺
public import Theaetetus.SiegelTuples

-- Even quadruples are degree-four Siegel data
public import Theaetetus.EvenSums

-- The manifest: public statements restated as compiler-checked examples
public import Theaetetus.Status
